// Trusted steps for .github/workflows/verify-programs.yml. This file always comes from the base branch.
// PR attestations are read only through the bounded reader below. Submitted source is fetched with git
// and otherwise only handed to containers: no cargo, rustc or toolchain runs on the host against it.
import { closeSync, constants, fstatSync, lstatSync, mkdirSync, openSync, readdirSync, readSync } from 'node:fs';
import { spawnSync } from 'node:child_process';
import { createHash } from 'node:crypto';
import { isAbsolute, join, resolve, sep } from 'node:path';
import { expectedBuild, normPath, validateProgramInput, validateProgramRecord, canonicalJson } from './program-schema.mjs';

export const LIMITS = { maxFileBytes: 64 * 1024, maxTotalBytes: 4 * 1024 * 1024, maxFiles: 512, maxDepth: 32 };
export const ELF_MAX_BYTES = 10 * 1024 * 1024;

const within = (root, p) => p === root || p.startsWith(root + sep);

// Rejects nesting deeper than maxDepth before JSON.parse allocates anything.
function checkDepth(text, maxDepth) {
  let depth = 0;
  let inString = false;
  for (let i = 0; i < text.length; i++) {
    const c = text[i];
    if (inString) {
      if (c === '\\') i++;
      else if (c === '"') inString = false;
    } else if (c === '"') inString = true;
    else if (c === '{' || c === '[') { if (++depth > maxDepth) throw new Error(`nesting deeper than ${maxDepth}`); }
    else if (c === '}' || c === ']') depth--;
  }
}

/**
 * Walk rel from root one component at a time with lstat. Any symlink (root included) throws. Returns the
 * final lstat, or null when a component does not exist. Any other error throws.
 */
function walk(root, rel) {
  const parts = rel.split(/[\\/]+/).filter(Boolean);
  let p = root;
  let st;
  for (const part of ['', ...parts]) {
    p = part ? join(p, part) : p;
    try { st = lstatSync(p); } catch (e) { if (e.code === 'ENOENT') return null; throw e; }
    if (st.isSymbolicLink()) throw new Error(`${p}: symlinks are not allowed`);
    if (part !== parts.at(-1) && !st.isDirectory()) throw new Error(`${p}: not a directory`);
  }
  return st;
}

/**
 * Bounded reader for the data directory of one checkout. Containment is anchored to the checkout root, and
 * every path component from that root down is checked to be a real directory or file (no symlinks). Reads
 * count against per-file, aggregate-byte and file-count limits before any parsing.
 */
export function boundedReader(checkoutRoot, dataRel = 'registry/programs', limits = LIMITS) {
  const root = resolve(checkoutRoot);
  if (!walk(root, '')?.isDirectory()) throw new Error(`${root}: checkout root missing`);
  let bytes = 0;
  let files = 0;
  const rel = (sub) => {
    const r = join(dataRel, sub);
    if (!within(root, resolve(root, r))) throw new Error(`${sub}: outside the checkout`);
    return r;
  };
  return {
    /** Names of *.json regular files in a subdirectory ('' for the data root); [] only when it does not exist. */
    list(sub = '') {
      const r = rel(sub);
      const st = walk(root, r);
      if (st === null) return [];
      if (!st.isDirectory()) throw new Error(`${r}: not a directory`);
      const entries = readdirSync(join(root, r), { withFileTypes: true }).filter((e) => e.name.endsWith('.json'));
      if ((files += entries.length) > limits.maxFiles) throw new Error(`more than ${limits.maxFiles} files`);
      for (const e of entries) if (!e.isFile()) throw new Error(`${join(r, e.name)}: not a regular file`);
      return entries.map((e) => e.name).sort();
    },
    json(sub) {
      const r = rel(sub);
      const st = walk(root, r);
      if (st === null) throw new Error(`${r}: missing`);
      if (!st.isFile()) throw new Error(`${r}: not a regular file`);
      const fd = openSync(join(root, r), constants.O_RDONLY | (constants.O_NOFOLLOW ?? 0));
      try {
        const size = fstatSync(fd).size;
        if (size > limits.maxFileBytes) throw new Error(`${r}: larger than ${limits.maxFileBytes} bytes`);
        if ((bytes += size) > limits.maxTotalBytes) throw new Error(`data larger than ${limits.maxTotalBytes} bytes in total`);
        const buf = Buffer.alloc(size);
        if (readSync(fd, buf, 0, size, 0) !== size) throw new Error(`${r}: changed while reading`);
        const text = buf.toString('utf8');
        checkDepth(text, limits.maxDepth);
        return JSON.parse(text);
      } finally {
        closeSync(fd);
      }
    },
  };
}

/** Validate every attestation and committed record under <checkoutRoot>/registry/programs. */
export function validateDataDir(checkoutRoot, limits = LIMITS) {
  const errors = [];
  const ids = [];
  let reader;
  let inputs;
  let records;
  try {
    reader = boundedReader(checkoutRoot, 'registry/programs', limits);
    inputs = reader.list('');
    records = reader.list('records');
  } catch (e) {
    return { ids, errors: [e.message] };
  }
  const read = (sub) => { try { return reader.json(sub); } catch (e) { errors.push(`${sub}: ${e.message}`); return undefined; } };
  const byId = new Map();
  for (const f of inputs) {
    const input = read(f);
    if (input === undefined) continue;
    const r = validateProgramInput(input, { fileName: f });
    if (r.ok) { ids.push(input.programId); byId.set(input.programId, input); } else errors.push(...r.errors.map((e) => `${f}: ${e}`));
  }
  for (const f of records) {
    const rec = read(`records/${f}`);
    if (rec === undefined) continue;
    const r = validateProgramRecord(rec);
    if (!r.ok) { errors.push(...r.errors.map((e) => `records/${f}: ${e}`)); continue; }
    const input = byId.get(rec.input.programId);
    if (f !== `${rec.input.programId}.json` || !input || canonicalJson(input) !== canonicalJson(rec.input)) {
      errors.push(`records/${f}: record does not match its input file`);
    }
  }
  return { ids, errors };
}

const DEV_NULL = process.platform === 'win32' ? 'NUL' : '/dev/null';
// LEANSVM_PROVE_RUNNER and LEANSVM_PROVE_IMAGE let the workflow pick the prove runner and pinned image.
const pickEnv = (env) => Object.fromEntries(['PATH', 'HOME', 'SystemRoot', 'TEMP', 'TMP', 'DOCKER_HOST', 'LEANSVM_PROVE_RUNNER', 'LEANSVM_PROVE_IMAGE'].filter((k) => env[k] !== undefined).map((k) => [k, env[k]]));
const SPARSE = 'registries.crates-io.protocol="sparse"';
const LIB_KINDS = ['lib', 'cdylib', 'rlib', 'dylib', 'staticlib'];

// upstream parse_output: stdout must end in exactly one stripped "\n".
function parseOutput(s) {
  if (!s.endsWith('\n')) throw new Error('unexpected output');
  return s.slice(0, -1);
}

/**
 * Upstream manifest lookup (solana-verify 0.6.0 find_relative_manifest_path_and_build_path, src/main.rs
 * lines 2079-2119), from `cargo metadata --no-deps` run in the container instead of host TOML parsing.
 * Returns the container paths exactly as upstream formats them (lines 1059 and 1064), double slash included.
 */
export function upstreamPaths(metadataJson, workdir, libraryName) {
  const meta = JSON.parse(metadataJson);
  const hits = (meta.packages ?? []).filter((p) => (p.targets ?? []).some((t) => t.name === libraryName && t.kind?.some((k) => LIB_KINDS.includes(k))));
  if (hits.length !== 1) throw new Error(`expected one package with library ${libraryName}, found ${hits.length}`);
  const manifest = hits[0].manifest_path;
  if (!manifest.startsWith(`${workdir}/`) || !manifest.endsWith('/Cargo.toml')) throw new Error('program manifest outside the mount');
  const rel = manifest.slice(workdir.length); // "/programs/vault/Cargo.toml", as p.replace(mount_path, "")
  return { manifestPath: `${workdir}/${rel}`, buildPath: `${workdir}/${rel.replace('Cargo.toml', '')}` };
}

/** Features cargo enables on the logic crate at containerDir, from `cargo tree --format "{p}|{f}"` lines. */
export function logicFeatures(treeOutput, containerDir) {
  const sets = new Set();
  for (const line of treeOutput.split('\n')) {
    const m = /^\S+ v\S+ \(([^)]*)\)(?: \(proc-macro\))?\|(.*)$/.exec(line.trim());
    if (m && m[1] === containerDir) sets.add(m[2]);
  }
  if (sets.size !== 1) throw new Error(sets.size ? 'logic crate resolved with more than one feature set' : 'logic crate is not a normal dependency of the program on the sbf target');
  const [f] = sets;
  return f ? [...new Set(f.split(','))].sort() : [];
}

/** solana-verify get_file_hash: SHA-256 of the file with trailing zero bytes trimmed. Rejects symlinks. */
export function hashExecutable(path) {
  const st = lstatSync(path);
  if (!st.isFile() || st.isSymbolicLink()) throw new Error(`${path}: not a regular file`);
  if (st.size > ELF_MAX_BYTES) throw new Error(`${path}: larger than ${ELF_MAX_BYTES} bytes`);
  const fd = openSync(path, constants.O_RDONLY | (constants.O_NOFOLLOW ?? 0));
  try {
    const buf = Buffer.alloc(st.size);
    readSync(fd, buf, 0, st.size, 0);
    let end = buf.length;
    while (end > 0 && buf[end - 1] === 0) end--;
    return createHash('sha256').update(buf.subarray(0, end)).digest('hex');
  } finally {
    closeSync(fd);
  }
}

/**
 * The exact commands the reproduce job runs, in order. Argv entries that are functions are filled from
 * earlier captures. The build is solana-verify 0.6.0's `build` (src/main.rs lines 1050-1181 at
 * 64a7fd4, Solana >= 1.17 images) run by hand, with two differences that do not change the output: the
 * source is mounted read-only with a separate writable target volume, and dependencies are fetched first
 * so the network is disconnected before any build script or compiler runs.
 */
export function reproducePlan(input, { work, verifierDir, repoUrl = input.repository.url, env = process.env }) {
  if (!isAbsolute(work) || !isAbsolute(verifierDir)) throw new Error('work and verifierDir must be absolute');
  if (within(resolve(verifierDir), resolve(work)) || within(resolve(work), resolve(verifierDir))) throw new Error('work must be separate from the verifier checkout');
  const { commit } = input.repository;
  const b = expectedBuild(input);
  const buildSrc = join(work, 'build-src');
  const proveSrc = join(work, 'prove-src');
  const out = join(work, 'target-out');
  const mount = b.mountPath === '.' ? buildSrc : resolve(buildSrc, b.mountPath);
  if (!within(buildSrc, mount)) throw new Error(`mount path ${b.mountPath} leaves the build copy`);
  const crateDir = normPath(input.proof.crateDir);
  const logicRel = b.mountPath === '.' ? crateDir : crateDir === b.mountPath ? '.' : crateDir.startsWith(`${b.mountPath}/`) ? crateDir.slice(b.mountPath.length + 1) : null;
  if (logicRel === null) throw new Error('proof.crateDir must be inside repository.subDir, or the build cannot see it');
  const specRel = input.proof.customSpecPath === undefined ? null : normPath(input.proof.customSpecPath);
  const specFile = specRel && resolve(proveSrc, specRel);
  if (specFile && !within(proveSrc, specFile)) throw new Error('proof.customSpecPath leaves the prove copy');
  const base = pickEnv(env);
  const gitEnv = { ...base, GIT_CONFIG_NOSYSTEM: '1', GIT_CONFIG_GLOBAL: DEV_NULL, GIT_TERMINAL_PROMPT: '0', GIT_LFS_SKIP_SMUDGE: '1' };
  const scheme = new URL(repoUrl).protocol.replace(':', '');
  const git = (dir, ...args) => ['git', '-c', `core.hooksPath=${DEV_NULL}`, '-c', 'core.symlinks=false', '-c', 'core.fsmonitor=false',
    '-c', 'protocol.allow=never', '-c', `protocol.${scheme}.allow=always`, '-c', 'submodule.recurse=false', '-C', dir, ...args];
  const fetch = (dir) => [
    { name: `fresh ${dir}`, mkdir: dir },
    { name: `git init ${dir}`, argv: git(dir, 'init', '-q', '--template='), env: gitEnv },
    { name: `git fetch ${dir}`, argv: git(dir, 'fetch', '-q', '--depth', '1', '--no-tags', '--no-recurse-submodules', repoUrl, commit), env: gitEnv },
    { name: `git checkout ${dir}`, argv: git(dir, 'checkout', '-q', '--detach', 'FETCH_HEAD'), env: gitEnv },
    { name: `verify commit ${dir}`, argv: git(dir, 'rev-parse', 'HEAD'), env: gitEnv, expect: commit },
  ];
  const lib = b.libraryName;
  const image = b.baseImage;
  const exec = (v, w, toolchain) => ['docker', 'exec', '-e', `RUSTUP_TOOLCHAIN=${toolchain}`, '-w', w, v.cid];
  // One `slug=function` per refinement, so prove checks exactly the attested function (receipt obligations
  // then carry the same function and spec, which sealing matches exactly).
  const specs = input.proof.refinements.map((r) => `${r.spec}=${r.function}`).join(',');
  const treeArgs = b.cargoArgs.filter((a) => a !== '--locked');
  const steps = [
    { name: 'fresh work dir', mkdir: work },
    ...fetch(proveSrc),
    ...fetch(buildSrc),
    // Compiler substitution (rustc-wrapper, rustflags, linker) and source generation in the logic crate
    // would break the source-to-proof link, so they are refused until the prover can bind to them.
    { name: 'unsupported build inputs', argv: git(buildSrc, 'ls-files', '-z'), env: gitEnv, check: (s) => unsupportedInputs(s) },
    { name: 'fresh output dir', mkdir: out },
    { name: 'target mountpoint', mkdir: join(mount, 'target'), existingOk: true },
    { name: 'image workdir', argv: ['docker', 'run', '--rm', '--network', 'none', image, 'pwd'], env: base, set: (s) => ({ workdir: absContainerPath(parseOutput(s)) }) },
    {
      name: 'start build container',
      // upstream line 1075: docker run --rm -v <mount>:<workdir> -dit <image> bash; here the source is read-only
      argv: (v) => ['docker', 'run', '--rm', '-v', `${mount}:${v.workdir}:ro`, '-v', `${out}:${v.workdir}/target`, '-dit', image, 'bash'],
      env: base,
      set: (s) => ({ cid: /^[0-9a-f]{12,64}$/.exec(parseOutput(s))?.[0] ?? fail('bad container id') }),
    },
    // The host env never reaches the container (only RUSTUP_TOOLCHAIN is passed); the image's own ENV must not set the profile or flags either.
    { name: 'container env', argv: (v) => ['docker', 'exec', '-w', '/', v.cid, 'env'], env: base, check: (s) => {
      const hit = s.split('\n').map((l) => l.split('=')[0]).filter((k) => /^(CARGO_PROFILE_|RUSTFLAGS$|CARGO_ENCODED_RUSTFLAGS$|CARGO_BUILD_RUSTFLAGS$)/.test(k));
      if (hit.length) throw new Error(`image environment sets ${hit.join(', ')}`);
    } },
    // upstream lines 1695-1714
    { name: 'container toolchain', argv: (v) => ['docker', 'exec', '-w', '/', v.cid, 'rustup', 'show', 'active-toolchain'], env: base, set: (s) => ({ toolchain: parseOutput(s).split(/\s+/)[0] || fail('no toolchain') }) },
    { name: 'locate program manifest', argv: (v) => [...exec(v, v.workdir, v.toolchain), 'cargo', 'metadata', '--no-deps', '--format-version', '1', '--offline'], env: base,
      set: (s, v) => {
        refuseCustomBuild(s, logicRel === '.' ? v.workdir : `${v.workdir}/${logicRel}`);
        const root = JSON.parse(s).workspace_root;
        if (typeof root !== 'string' || (root !== v.workdir && !root.startsWith(`${v.workdir}/`))) throw new Error('workspace root outside the mount');
        return { ...upstreamPaths(s, v.workdir, lib), rootManifest: join(mount, root.slice(v.workdir.length), 'Cargo.toml') };
      } },
    // Profile settings change the compiled logic without any build script; parsed with Python's tomllib (data only).
    { name: 'release profile', argv: (v) => [PYTHON, '-I', '-c', TOML_TO_JSON, v.rootManifest], env: base, set: (s) => { checkReleaseProfile(JSON.parse(s)); return {}; } },
    { name: 'platform-tools toolchain', argv: (v) => ['docker', 'exec', '-w', '/', v.cid, 'rustup', 'toolchain', 'list'], env: base, set: (s) => sbfToolchain(s, b.arch) },
    // Fetch with the cargo that later reads the cache offline: cargo 1.85 renamed the registry cache dir, so a host-cargo fetch is invisible to an older platform-tools cargo.
    { name: 'fetch dependencies', argv: (v) => [...exec(v, v.buildPath, v.sbfToolchain), 'cargo', 'fetch', '--config', SPARSE, '--locked', '--manifest-path', v.manifestPath], env: base },
    { name: 'disconnect network', argv: (v) => ['docker', 'network', 'disconnect', 'bridge', v.cid], env: base },
    {
      name: 'resolve logic crate features',
      // cargo tree runs no build scripts; it resolves features for the sbf target with the platform-tools rustc.
      argv: (v) => [...exec(v, v.buildPath, v.sbfToolchain), 'cargo', 'tree', '--manifest-path', v.manifestPath, '--offline', '--locked', '--target', v.sbfTarget,
        '-e', 'normal', '--prefix', 'none', '--no-dedupe', '--format', '{p}|{f}', ...treeArgs],
      env: base,
      set: (s, v) => ({ logicFeatures: logicFeatures(s, logicRel === '.' ? v.workdir : `${v.workdir}/${logicRel}`) }),
    },
    {
      name: 'cargo build-sbf',
      // upstream lines 1150-1180
      argv: (v) => [...exec(v, v.buildPath, v.toolchain), 'cargo', 'build-sbf', ...(b.arch === 'default' ? [] : ['--arch', b.arch]), '--', '--config', SPARSE, '--locked', '--manifest-path', v.manifestPath, ...b.cargoArgs],
      env: base,
    },
    { name: 'stop build container', argv: (v) => ['docker', 'kill', v.cid], env: base },
    { name: 'executable hash', set: () => ({ executableHash: hashExecutable(join(out, 'deploy', `${lib}.so`)) }) },
    { name: 'prove copy untouched', argv: git(proveSrc, 'status', '--porcelain', '--ignored', '--untracked-files=all'), env: gitEnv, expect: '' },
    { name: 'prove copy at commit', argv: git(proveSrc, 'rev-parse', 'HEAD'), env: gitEnv, expect: commit },
    ...(specRel ? [{ name: 'custom spec file', set: () => {
      if (!walk(proveSrc, specRel)?.isFile()) fail(`${specRel} is not a regular file in the prove copy`);
      return {};
    } }] : []),
    {
      name: 'lean-solana prove',
      argv: (v) => ['node', join(verifierDir, 'packages/cli/bin/leansvm.mjs'), 'prove', join(proveSrc, crateDir), '--spec', specs, '--json',
        ...(input.proof.proofPackagePath ? ['--proofs', join(proveSrc, normPath(input.proof.proofPackagePath))] : []),
        ...(specFile ? ['--spec-file', specFile] : []), '--no-default-features',
        ...(v.logicFeatures.length ? ['--features', v.logicFeatures.join(',')] : [])],
      env: base,
      cwd: work,
      set: (s) => ({ prove: s }),
    },
  ];
  return { buildSrc, proveSrc, mount, out, steps };
}

function fail(msg) { throw new Error(msg); }

/**
 * The platform-tools toolchain cargo build-sbf linked into rustup (for example 1.89.0-sbpf-solana-v1.52, or
 * "solana" on older releases) and its target triple. Exactly one is required.
 */
export function sbfToolchain(rustupList, arch = 'default') {
  const names = rustupList.split('\n').map((l) => l.trim()).filter((l) => /solana/.test(l) && !/\(.*default.*\)/.test(l)).map((l) => l.split(/\s+/)[0]);
  if (names.length !== 1) throw new Error(`expected one platform-tools toolchain in the image, found ${names.length}`);
  const [name] = names;
  if (!/^[A-Za-z0-9_.-]+$/.test(name)) throw new Error('bad toolchain name');
  const sbpf = /sbpf/.test(name);
  if (!sbpf && arch !== 'default' && arch !== 'v0') throw new Error(`--arch ${arch} needs an sbpf platform-tools toolchain`);
  const sbfTarget = sbpf ? `sbpf${arch === 'default' || arch === 'v0' ? '' : arch}-solana-solana` : 'sbf-solana-solana';
  return { sbfToolchain: name, sbfTarget };
}
const absContainerPath = (p) => (/^\/[A-Za-z0-9_./-]*$/.test(p) && !p.includes('//') ? p.replace(/\/$/, '') || fail('workdir is /') : fail('bad image workdir'));

// rust-toolchain files need no check: RUSTUP_TOOLCHAIN on every exec takes precedence over them.
function unsupportedInputs(lsFilesZ) {
  const bad = lsFilesZ.split('\0').filter((f) => /(^|\/)\.cargo\/config(\.toml)?$/.test(f));
  if (bad.length) throw new Error(`unsupported build inputs: ${bad.join(', ')}`);
}

/**
 * Refuse a logic crate with a build script, however its manifest declares it: cargo itself reports every
 * build script (build.rs or any form of the `build` key) as a target of kind "custom-build". The logic
 * crate must appear in `cargo metadata --no-deps` (path dependencies inside the workspace are members).
 */
export function refuseCustomBuild(metadataJson, crateDir) {
  const meta = JSON.parse(metadataJson);
  const pkg = (meta.packages ?? []).find((p) => typeof p.manifest_path === 'string' && p.manifest_path.replace(/[\\/]Cargo\.toml$/, '') === crateDir);
  if (!pkg) throw new Error('logic crate is not a workspace member of the program build');
  if ((pkg.targets ?? []).some((t) => t.kind?.includes('custom-build'))) throw new Error(`unsupported build inputs: logic crate ${pkg.name} has a build script`);
  return pkg.name;
}

const PYTHON = process.platform === 'win32' ? 'python' : 'python3';
const TOML_TO_JSON = 'import json,sys,tomllib\nd=tomllib.load(open(sys.argv[1],"rb"))\nprint(json.dumps({"profile":d.get("profile",{}),"cargoFeatures":d.get("cargo-features",[])}))';

/**
 * cargo-build-sbf builds with the release profile. [profile.release] itself must set overflow-checks = true
 * (Aeneas treats overflow as failure, so a wrapping build would diverge from the proof) and must not enable
 * debug-assertions. Package overrides are refused outright, so Cargo's override precedence never matters.
 * Any profile key that hands the compiler flags (rustflags, or the profile-rustflags cargo feature) is refused.
 */
export function checkReleaseProfile({ profile = {}, cargoFeatures = [] }) {
  const bad = [];
  if (Array.isArray(cargoFeatures) && cargoFeatures.includes('profile-rustflags')) bad.push('cargo-features profile-rustflags');
  const walk = (t, path) => {
    if (!t || typeof t !== 'object') return;
    for (const [k, v] of Object.entries(t)) {
      if (k === 'rustflags') bad.push(`${path}.rustflags`);
      walk(v, `${path}.${k}`);
    }
  };
  walk(profile, 'profile');
  const release = profile.release ?? {};
  if (release.package !== undefined) bad.push('profile.release.package overrides are not allowed');
  if (release['debug-assertions'] !== undefined && release['debug-assertions'] !== false) bad.push('profile.release.debug-assertions must not be enabled');
  if (release['overflow-checks'] !== true) bad.push('profile.release.overflow-checks = true is required');
  if (bad.length) throw new Error(`unsupported release profile: ${bad.join('; ')}`);
}

const defaultExec = (argv, { env, cwd }) => spawnSync(argv[0], argv.slice(1), { env, cwd, encoding: 'utf8', maxBuffer: 16 * 1024 * 1024, stdio: ['ignore', 'pipe', 'inherit'] });

/** Run a plan. Throws { step, code } on the first failure. Returns the captured values. */
export function runPlan(plan, { exec = defaultExec } = {}) {
  const v = {};
  for (const s of plan.steps) {
    const stop = (msg, code = null) => { throw Object.assign(new Error(`${s.name}: ${msg}`), { step: s.name, code }); };
    if (s.mkdir) {
      try { mkdirSync(s.mkdir, s.existingOk ? { recursive: true } : undefined); } catch (e) { stop(e.code ?? e.message); } // fresh unless existingOk
      continue;
    }
    let stdout = '';
    if (s.argv) {
      const argv = typeof s.argv === 'function' ? s.argv(v) : s.argv;
      const r = exec(argv, { env: s.env, cwd: s.cwd });
      if (r.status !== 0) stop(`failed (exit ${r.status ?? r.error?.code})`, r.status);
      stdout = r.stdout ?? '';
      if (s.expect !== undefined && stdout.trim() !== s.expect) stop('unexpected output');
    }
    try {
      s.check?.(stdout);
      if (s.set) Object.assign(v, s.set(stdout, v));
    } catch (e) {
      stop(e.message);
    }
  }
  return v;
}
