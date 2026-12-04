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
export const IMAGE = process.env.LEANSVM_PROVE_IMAGE ?? 'leansvm-prove:bdd300b';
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

/** Bash for the translate stage: copy the staged crate, run Charon, write the LLBC to `out`. */
export function translateScript({ src, out, home, features, defaultFeatures, llbc }) {
  const cargoArgs = [];
  if (features.length) cargoArgs.push('--features', features.join(','));
  if (!defaultFeatures) cargoArgs.push('--no-default-features');
  return [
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
    `cp -r ${q(src)}/. "$W"/`,
    'cd "$W"',
    // No build scripts or proc macros anywhere in the resolved graph (cargo metadata runs neither).
    // Offline: a dependency that is not already present fails here, before anything is compiled.
    '"$TC/bin/cargo" metadata --format-version 1 --offline --all-features > "$D/meta.json"',
    `node -e ${q(BUILD_TARGET_CHECK)} "$D/meta.json"`,
    'rm "$D/meta.json"',
    'echo "@@CHARON_VERSION@@ $(charon version)"',
    `charon cargo --preset=aeneas --dest-file "$D/${llbc}"${cargoArgs.length ? ` -- ${cargoArgs.map(q).join(' ')}` : ''}`,
    `mkdir -p ${q(out)}`,
    `cp "$D/${llbc}" ${q(out)}/${llbc}`,
    'rm -rf "$W" "$D"',
  ].join('\n');
}

/** Arguments for check-stage.mjs. */
export function checkArgs({ pkg, llbc, obligationsFile, specs, proofs, home }) {
  return [`${pkg}/src/check-stage.mjs`, '--home', home, '--llbc', llbc, '--obligations', `@${obligationsFile}`,
    '--specs', specs.join(','), ...(proofs ? ['--proofs', proofs] : [])];
}

/** docker run args for the translate container: no network, only the staged crate (read-only) and the LLBC out dir. */
export function dockerTranslateArgs(stage) {
  return ['run', '--rm', '-i', '--network', 'none',
    '-v', `${toDockerPath(path.join(stage, 'crate'))}:/src:ro`, '-v', `${toDockerPath(path.join(stage, 'llbc'))}:/out`,
    IMAGE, 'bash', '-l', '-s'];
}

/** docker run args for the check container: no network, the LLBC dir, prove package, specs and proofs, all read-only. */
export function dockerCheckArgs({ stage, llbcName, specs, proofs }) {
  const mounts = ['-v', `${toDockerPath(path.join(stage, 'llbc'))}:/in:ro`, '-v', `${toDockerPath(PKG)}:/opt/prove:ro`];
  const inSpecs = specs.map((s, i) => { mounts.push('-v', `${toDockerPath(s)}:/specs/${i}:ro`); return `/specs/${i}`; });
  if (proofs) mounts.push('-v', `${toDockerPath(proofs)}:/proofs:ro`);
  mounts.push('-v', `${toDockerPath(path.join(stage, 'obligations.json'))}:/obligations.json:ro`);
  return ['run', '--rm', '--network', 'none', ...mounts, IMAGE, 'node',
    ...checkArgs({ pkg: '/opt/prove', llbc: `/in/${llbcName}`, obligationsFile: '/obligations.json', specs: inSpecs, proofs: proofs && '/proofs', home: IMAGE_HOME })];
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

export function imageDigest() {
  const r = exec('docker', ['image', 'inspect', '--format', '{{.Id}}', IMAGE]);
  return r.status === 0 ? r.out.trim() : null;
}

/**
 * Translate stage. `stage` is a host directory holding the staged crate under `crate/`; the LLBC lands in
 * `stage/llbc/`. Returns { status, out, charon }.
 */
export function runTranslate(runner, { stage, features, defaultFeatures, llbc }) {
  let r;
  if (runner === 'docker') {
    const script = translateScript({ src: '/src', out: '/out', home: IMAGE_HOME, features, defaultFeatures, llbc });
    r = exec('docker', dockerTranslateArgs(stage), script);
  } else {
    const p = runner === 'wsl' ? toWslPath : (x) => x;
    r = bash(runner, translateScript({ src: p(path.join(stage, 'crate')), out: p(path.join(stage, 'llbc')), home: '$HOME/.leansvm-prove', features, defaultFeatures, llbc }));
  }
  const charon = /@@CHARON_VERSION@@ (.*)/.exec(r.out)?.[1]?.trim() ?? null;
  return { ...r, charon };
}

/** Check stage. Returns { status, out, result } where `result` is check-stage's JSON or null. */
export function runCheck(runner, { stage, llbcName, specs, proofs }) {
  let r;
  if (runner === 'docker') {
    r = exec('docker', dockerCheckArgs({ stage, llbcName, specs, proofs }));
  } else {
    const p = runner === 'wsl' ? toWslPath : (x) => x;
    const args = checkArgs({ pkg: p(PKG), llbc: p(path.join(stage, 'llbc', llbcName)), obligationsFile: p(path.join(stage, 'obligations.json')),
      specs: specs.map(p), proofs: proofs && p(proofs), home: '$HOME/.leansvm-prove' });
    r = bash(runner, `export PATH=$HOME/.elan/bin:$PATH\nnode ${args.map((a) => (a.startsWith('$HOME') ? `"${a}"` : q(a))).join(' ')}`);
  }
  const m = /@@PROVE_RESULT@@ (.*)/.exec(r.out);
  return { ...r, result: m ? JSON.parse(m[1]) : null };
}
