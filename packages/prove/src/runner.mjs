// Where the Linux toolchain runs and how commands reach it.
//   wsl    : Windows host, toolchain installed in a WSL distro under ~/.leansvm-prove
//   local  : Linux host (CI), toolchain under ~/.leansvm-prove
//   docker : two containers from the pinned image. The translate container (cargo + charon, which run
//            the crate's build scripts and proc macros) has no network and sees only a staged copy of the
//            crate. The check container (Aeneas, bridge, lake, axiom audit) has no network and receives
//            only the LLBC file, so crate code cannot touch the proof workspace or the audit.
import { spawnSync } from 'node:child_process';
import path from 'node:path';
import { fileURLToPath } from 'node:url';

export const PKG = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
// Set to 'sha256:<64 hex>' once .github/workflows/publish-prove-image.yml has published the image.
// Published 5 Dec 2026 by publish-prove-image.yml (run 47476455774) from Dockerfile.aeneas.
export const PREBUILT_IMAGE_DIGEST = 'sha256:4d7cc65964bec47a6120a5a02a3e34c0e063b7bc6d9546afa998b0b303281559';
export const LOCAL_IMAGE = 'leansvm-prove:bdd300b';
/** The image prove runs: LEANSVM_PROVE_IMAGE, else the pinned GHCR digest, else the locally built tag. */
export const imageFor = (digest = PREBUILT_IMAGE_DIGEST, env = process.env) =>
  env.LEANSVM_PROVE_IMAGE ?? (digest ? `ghcr.io/kaylum54/leansvm-prove@${digest}` : LOCAL_IMAGE);
export const IMAGE = imageFor();
export const isPinned = (ref) => /@sha256:[0-9a-f]{64}$/.test(ref);
export const WSL_DISTRO = process.env.LEANSVM_PROVE_WSL_DISTRO ?? 'Ubuntu';
export const IMAGE_HOME = '/opt/leansvm-prove';

/** `C:\Users\x` -> `/mnt/c/Users/x` (WSL). Linux paths pass through. */
export function toWslPath(p) {
  const m = /^([A-Za-z]):[\\/](.*)$/.exec(p);
  return m ? `/mnt/${m[1].toLowerCase()}/${m[2].replace(/\\/g, '/')}` : p.replace(/\\/g, '/');
}

/** `C:\Users\x` -> `C:/Users/x` for `docker run -v` on Docker Desktop. Linux paths pass through. */
export function toDockerPath(p) {
  const m = /^([A-Za-z]):[\\/](.*)$/.exec(p);
  return m ? `${m[1].toUpperCase()}:/${m[2].replace(/\\/g, '/')}` : p.replace(/\\/g, '/');
}

/** The only file name the check stage reads; Charon is told to write exactly this. */
/** The one LLBC file Charon is told to write. Aeneas names the Lean module after it (`my_crate` -> `MyCrate`). */
export function llbcFile(crateName) {
  const n = crateName.replace(/-/g, '_');
  if (!/^[A-Za-z_]\w*$/.test(n)) throw new Error(`bad crate name "${crateName}"`);
  return `${n}.llbc`;
}

// A Charon --opaque pattern for one of the crate's own items: `crate::m::f`, `crate::m::_::f`,
// `crate::m::{impl core::fmt::Display for _}::fmt`. No quotes or other shell characters.
export const SEAL_PATTERN = /^crate::[A-Za-z0-9_:{}<>, &*]+$/;

const q = (s) => `'${String(s).replace(/'/g, `'\\''`)}'`;

// Registry packages whose build scripts or proc macros prove would accept. Empty: crates.io build scripts
// cannot be vetted here, so any registry dependency with one is refused.
export const BUILD_SCRIPT_ALLOW = [];

/**
 * Packages in a `cargo metadata` graph (all features, all platforms) that have a build script or a proc
 * macro, except allowlisted registry packages. Runs inside the translate stage via `node -e`, so it must
 * stay self-contained.
 */
export function buildTargets(meta, allow) {
  return meta.packages
    .filter((p) => p.targets.some((t) => t.kind.some((k) => k === 'custom-build' || k === 'proc-macro'))
      && !(String(p.source).startsWith('registry+') && allow.includes(p.name)))
    .map((p) => `${p.name} ${p.version} (${p.source ?? 'path'})`);
}

export const BUILD_TARGET_CHECK =`const bad = (${buildTargets})(JSON.parse(require('fs').readFileSync(process.argv[1], 'utf8')), ${JSON.stringify(BUILD_SCRIPT_ALLOW)});
if (bad.length) { console.log('@@REFUSED@@ ' + bad.join('; ')); process.exit(3); }`;

/**
 * Bash for the translate stage: copy the staged tree, run Charon in the target crate (`targetRel` inside the
 * staged workspace), write the LLBC to `out`. `includes` are the Rust names of the staged path-dependency
 * crates: Charon translates their bodies instead of leaving them as axioms (SPIKE-CHECKS Q6).
 */
function checkTargetRel(targetRel) {
  if (targetRel !== '.' && (!/^[A-Za-z0-9_./-]+$/.test(targetRel) || targetRel.split('/').some((s) => s === '..' || s === '' || s === '.'))) {
    throw new Error(`bad staged crate path "${targetRel}"`);
  }
}

function cargoArgsOf(features, defaultFeatures) {
  const cargoArgs = [];
  if (features.length) cargoArgs.push('--features', features.join(','));
  if (!defaultFeatures) cargoArgs.push('--no-default-features');
  return cargoArgs;
}

/** Charon's pinned toolchain on PATH as $TC, resolved from outside the crate dir; leaves the shell in "$D". */
const toolchainLines = (home) => [
  'set -e',
  `export PATH=${home}/bin:$HOME/.cargo/bin:$PATH`,
  // Fresh empty dirs: the crate copy, and a separate dir for the one LLBC file Charon is told to write.
  'W=$(mktemp -d); D=$(mktemp -d)',
  // Nothing in the crate may choose the toolchain. Resolve Charon's pinned toolchain from outside the crate
  // dir; RUSTUP_TOOLCHAIN outranks any rust-toolchain file, and Charon itself runs `rustup run <pin>`.
  'cd "$D"',
  'unset CHARON_TOOLCHAIN_IS_IN_PATH',
  'export RUSTUP_HOME=$HOME/.rustup CARGO_HOME=$HOME/.cargo',
  'RUSTUP_TOOLCHAIN=$(charon toolchain-version); export RUSTUP_TOOLCHAIN',
  'TC=$(charon toolchain-path)',
  'test -x "$TC/bin/cargo"',
  'export PATH="$TC/bin:$PATH"',
];

/**
 * --model: the crate's own tests named after each model, on a fresh copy of the unchanged source, one cargo run
 * per model. This is its own stage (its own container under Docker), so nothing the tests write reaches the tree
 * Charon translates. Each passing test is printed as `@@MODEL_TEST_OK_<nonce>@@ <model> <test>`: the nonce comes
 * from the host, so crate text in the output cannot forge one.
 */
export function modelTestScript({ src, home, features, defaultFeatures, targetRel = '.', models, nonce }) {
  checkTargetRel(targetRel);
  for (const t of models) if (!/^[A-Za-z_]\w*$/.test(t)) throw new Error(`bad model name "${t}"`);
  if (!/^[0-9a-f]{16,64}$/.test(nonce)) throw new Error('bad nonce');
  const cargoArgs = cargoArgsOf(features, defaultFeatures);
  return [
    ...toolchainLines(home),
    `cp -r ${q(src)}/. "$W"/`,
    targetRel === '.' ? 'cd "$W"' : `cd "$W"/${q(targetRel)}`,
    '"$TC/bin/cargo" metadata --format-version 1 --offline --all-features > "$D/meta.json"',
    `node -e ${q(BUILD_TARGET_CHECK)} "$D/meta.json"`,
    ...models.flatMap((m) => [
      `CARGO_TARGET_DIR="$D/t" "$TC/bin/cargo" test --offline --lib${cargoArgs.length ? ` ${cargoArgs.map(q).join(' ')}` : ''} -- ${q(m)} > "$D/test.log" 2>&1 && T=0 || T=$?`,
      `sed -n 's/^test \\(.*\\) \\.\\.\\. ok$/@@MODEL_TEST_OK_${nonce}@@ ${m} \\1/p' "$D/test.log"`,
      'if [ "$T" -ne 0 ]; then tail -60 "$D/test.log"; echo "@@MODEL_TEST_FAILED@@"; rm -rf "$W" "$D"; exit 4; fi',
    ]),
    'rm -rf "$W" "$D"',
  ].join('\n');
}

export function translateScript({ src, out, home, features, defaultFeatures, llbc, targetRel = '.', includes = [], opaque = [], overlay = null }) {
  checkTargetRel(targetRel);
  for (const c of includes) if (!/^[A-Za-z_]\w*$/.test(c)) throw new Error(`bad crate name "${c}"`);
  for (const p of opaque) if (!SEAL_PATTERN.test(p)) throw new Error(`bad --seal pattern "${p}"`);
  const cargoArgs = cargoArgsOf(features, defaultFeatures);
  return [
    ...toolchainLines(home),
    `cp -r ${q(src)}/. "$W"/`,
    targetRel === '.' ? 'cd "$W"' : `cd "$W"/${q(targetRel)}`,
    // No build scripts or proc macros anywhere in the resolved graph (cargo metadata runs neither).
    // Offline: a dependency that is not already present fails here, before anything is compiled.
    '"$TC/bin/cargo" metadata --format-version 1 --offline --all-features > "$D/meta.json"',
    `node -e ${q(BUILD_TARGET_CHECK)} "$D/meta.json"`,
    'rm "$D/meta.json"',
    // --model: the redirected copy (orig's body replaced by a call to its model) is laid over it, for Charon alone.
    ...(overlay ? [`cp -r ${q(overlay)}/. "$W"/`] : []),
    'echo "@@CHARON_VERSION@@ $(charon version)"',
    `charon cargo --preset=aeneas${includes.map((c) => ` --include ${q(c)}`).join('')}${opaque.map((p) => ` --opaque ${q(p)}`).join('')} --dest-file "$D/${llbc}"${cargoArgs.length ? ` -- ${cargoArgs.map(q).join(' ')}` : ''}`,
    `mkdir -p ${q(out)}`,
    `cp "$D/${llbc}" ${q(out)}/${llbc}`,
    'rm -rf "$W" "$D"',
  ].join('\n');
}

/** docker run args for the model test container: no network, only the staged crate (read-only). */
export function dockerModelTestArgs(stage) {
  return ['run', '--rm', '-i', '--network', 'none', '-v', `${toDockerPath(path.join(stage, 'crate'))}:/src:ro`, IMAGE, 'bash', '-l', '-s'];
}

/** Model test stage (--model). Returns { status, out }. */
export function runModelTests(runner, { stage, ...opts }) {
  if (runner === 'docker') return exec('docker', dockerModelTestArgs(stage), modelTestScript({ src: '/src', home: IMAGE_HOME, ...opts }));
  const p = runner === 'wsl' ? toWslPath : (x) => x;
  return bash(runner, modelTestScript({ src: p(path.join(stage, 'crate')), home: '$HOME/.leansvm-prove', ...opts }));
}

/** Arguments for check-stage.mjs. */
export function checkArgs({ pkg, llbc, obligationsFile, specs, proofs, specFile, home, contracts = [] }) {
  return [`${pkg}/src/check-stage.mjs`, '--home', home, '--llbc', llbc, '--obligations', `@${obligationsFile}`,
    '--specs', specs.join(','), ...(proofs ? ['--proofs', proofs] : []), ...(specFile ? ['--spec-file', specFile] : []),
    ...(contracts.length ? ['--contracts', contracts.join(',')] : [])];
}

/** docker run args for the translate container: no network, only the staged crate (read-only) and the LLBC out dir. */
export function dockerTranslateArgs(stage, overlay = false) {
  return ['run', '--rm', '-i', '--network', 'none',
    '-v', `${toDockerPath(path.join(stage, 'crate'))}:/src:ro`, '-v', `${toDockerPath(path.join(stage, 'llbc'))}:/out`,
    ...(overlay ? ['-v', `${toDockerPath(path.join(stage, 'overlay'))}:/overlay:ro`] : []),
    IMAGE, 'bash', '-l', '-s'];
}

/**
 * docker run args for the check container: no network, the LLBC dir, prove package, specs, proofs and the
 * staged author spec file (`specFile`, the copy the host hashed), all read-only.
 */
export function dockerCheckArgs({ stage, llbcName, specs, proofs, specFile, contracts }) {
  const mounts = ['-v', `${toDockerPath(path.join(stage, 'llbc'))}:/in:ro`, '-v', `${toDockerPath(PKG)}:/opt/prove:ro`];
  const inSpecs = specs.map((s, i) => { mounts.push('-v', `${toDockerPath(s)}:/specs/${i}:ro`); return `/specs/${i}`; });
  if (proofs) mounts.push('-v', `${toDockerPath(proofs)}:/proofs:ro`);
  mounts.push('-v', `${toDockerPath(path.join(stage, 'obligations.json'))}:/obligations.json:ro`);
  if (specFile) mounts.push('-v', `${toDockerPath(specFile)}:/custom-spec.lean:ro`);
  return ['run', '--rm', '--network', 'none', ...mounts, IMAGE, 'node',
    ...checkArgs({ pkg: '/opt/prove', llbc: `/in/${llbcName}`, obligationsFile: '/obligations.json', specs: inSpecs, proofs: proofs && '/proofs',
      specFile: specFile && '/custom-spec.lean', home: IMAGE_HOME, contracts })];
}

function exec(cmd, args, input) {
  const r = spawnSync(cmd, args, { input, encoding: 'utf8', maxBuffer: 256 * 1024 * 1024 });
  return { status: r.error ? 127 : r.status, out: `${r.stdout ?? ''}${r.stderr ?? ''}${r.error ? r.error.message : ''}` };
}

/** Run a bash script in the Linux environment of a non-docker runner. */
export function bash(runner, script) {
  return runner === 'wsl'
    ? exec('wsl', ['-d', WSL_DISTRO, '--', 'bash', '-l', '-s'], script)
    : exec('bash', ['-l', '-s'], script);
}

/** Probe which runner can execute. Returns null when none is set up. */
export function detectRunner(requested = process.env.LEANSVM_PROVE_RUNNER, probe = { bash, exec }) {
  const ready = (r) => {
    if (r === 'docker') return probe.exec('docker', ['image', 'inspect', '--format', '{{.Id}}', IMAGE]).status === 0;
    return probe.bash(r, 'test -x ~/.leansvm-prove/bin/aeneas && test -x ~/.leansvm-prove/bin/charon && test -f ~/.leansvm-prove/ws/lake-manifest.json').status === 0;
  };
  if (requested) return ['wsl', 'local', 'docker'].includes(requested) && ready(requested) ? requested : null;
  const order = process.platform === 'win32' ? ['wsl', 'docker'] : ['local', 'docker'];
  return order.find(ready) ?? null;
}

/** What the receipt records for the image: the digest reference itself when pinned, else the local image id. */
export function imageDigest(image = IMAGE, execFn = exec) {
  const r = execFn('docker', ['image', 'inspect', '--format', '{{.Id}}', image]);
  if (r.status !== 0) return null;
  return isPinned(image) ? image : r.out.trim();
}

// At most one heavy stage at a time per machine on WSL and local runners, which share ~/.leansvm-prove/ws.
// The kernel drops a flock when its holder dies, so a killed run never leaves a stale lock.
export const WS_LOCK = 'exec 9>"$HOME/.leansvm-prove/ws.lock"\nflock -w 3600 9 || { echo "prove: waited an hour for ~/.leansvm-prove/ws.lock"; exit 75; }';

/** Bash for the translate stage on a WSL or local runner. */
export function hostTranslateScript(runner, { stage, overlay = false, ...opts }) {
  const p = runner === 'wsl' ? toWslPath : (x) => x;
  return `${WS_LOCK}\n${translateScript({ src: p(path.join(stage, 'crate')), out: p(path.join(stage, 'llbc')), home: '$HOME/.leansvm-prove', ...opts,
    overlay: overlay ? p(path.join(stage, 'overlay')) : null })}`;
}

/** Bash for the check stage on a WSL or local runner. */
export function hostCheckScript(runner, { stage, llbcName, specs, proofs, specFile, contracts }) {
  const p = runner === 'wsl' ? toWslPath : (x) => x;
  const args = checkArgs({ pkg: p(PKG), llbc: p(path.join(stage, 'llbc', llbcName)), obligationsFile: p(path.join(stage, 'obligations.json')),
    specs: specs.map(p), proofs: proofs && p(proofs), specFile: specFile && p(specFile), home: '$HOME/.leansvm-prove', contracts });
  return `${WS_LOCK}\nexport PATH=$HOME/.elan/bin:$PATH\nnode ${args.map((a) => (a.startsWith('$HOME') ? `"${a}"` : q(a))).join(' ')}`;
}

/**
 * Translate stage. `stage` is a host directory holding the staged crate under `crate/`; the LLBC lands in
 * `stage/llbc/`. Returns { status, out, charon }.
 */
export function runTranslate(runner, { stage, overlay = false, ...opts }) {
  let r;
  if (runner === 'docker') {
    const script = translateScript({ src: '/src', out: '/out', home: IMAGE_HOME, ...opts, overlay: overlay ? '/overlay' : null });
    r = exec('docker', dockerTranslateArgs(stage, overlay), script);
  } else {
    r = bash(runner, hostTranslateScript(runner, { stage, overlay, ...opts }));
  }
  const charon = /@@CHARON_VERSION@@ (.*)/.exec(r.out)?.[1]?.trim() ?? null;
  return { ...r, charon };
}

/** Check stage. Returns { status, out, result } where `result` is check-stage's JSON or null. */
export function runCheck(runner, { stage, llbcName, specs, proofs, specFile, contracts = [] }) {
  let r;
  if (runner === 'docker') {
    r = exec('docker', dockerCheckArgs({ stage, llbcName, specs, proofs, specFile, contracts }));
  } else {
    r = bash(runner, hostCheckScript(runner, { stage, llbcName, specs, proofs, specFile, contracts }));
  }
  const m = /@@PROVE_RESULT@@ (.*)/.exec(r.out);
  return { ...r, result: m ? JSON.parse(m[1]) : null };
}
