// `lean-solana prove`: check that plain-Rust logic functions refine a Lean Directory spec.
// Host side: discover and stage the crate, run translate and check stages through a runner, build the receipt.
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { lintUserProof, RESERVED_PROOF_FILES } from './bridge.mjs';
import { discoverCrate, resolveFeatures, stageCrate, treeSha256 } from './discover.mjs';
import { lintWrappers } from './lint.mjs';
import { IMAGE, llbcFile, PKG, bash, detectRunner, imageDigest, runCheck, runTranslate } from './runner.mjs';
import { SPECS, parseSpecArg } from './specs.mjs';

export { parseSpecArg, SPECS } from './specs.mjs';
export { auditAnnotations } from './audit-annotations.mjs';

export const MODE = 'aeneas-core-extract';
export const DEFAULT_SPEC_DIRS = [path.join(PKG, '..', 'vault-specs'), path.join(PKG, '..', 'share-math'), path.join(PKG, '..', 'amm-math')];
export const DEFAULT_LEAN_DIRS = [path.join(PKG, '..', 'vault-specs', 'VaultSpecs'), path.join(PKG, '..', 'share-math', 'ShareMath'), path.join(PKG, '..', 'amm-math', 'AmmMath')];

export const OUT_OF_SCOPE = ['Anchor macros', 'Borsh deserialization', 'CPI dispatch', 'sBPF compiler'];
// What a "proven" status rests on besides the Lean kernel.
export const TRUSTED = [
  'rustc MIR, Charon LLBC extraction, Aeneas LLBC-to-Lean translation, and Aeneas Std scalar library',
  'Anchor account macros, Borsh deserialization, CPI calls, and sBPF compilation',
  'Wrapper argument correspondence between Anchor handlers and pure-logic functions (checked by Rust unit tests and static wrapper lint)',
  'The Lean Directory spec definitions (VaultSpecs, ShareMath, AmmMath) the theorems refer to',
];

const git = (dir, args) => {
  const r = spawnSync('git', ['-C', dir, ...args], { encoding: 'utf8' });
  return r.status === 0 ? r.stdout.trim() : null;
};

/**
 * Assemble the receipt. `check` is check-stage's JSON (or null when the stage did not run).
 */
export function buildReceipt({ crate, targetDir = crate.root, gitCommit = null, sourceSha256 = crate.sourceSha256, features, defaultFeatures,
  obligations, translate, check, runner, images, lint = { links: [], errors: [] } }) {
  const byFn = new Map((check?.obligations ?? []).map((o) => [o.function, o]));
  const failAll = !check || check.stage !== 'lean';
  const why = translate?.status !== 0 ? `translation failed:\n${(translate?.out ?? '').slice(-3000)}`
    : check?.stage === 'aeneas' ? `aeneas failed:\n${check.log}` : 'the check stage did not report';
  const obs = obligations.map((o) => {
    const r = byFn.get(o.function);
    const base = { function: o.function, spec: o.slug, theorem: r?.theorem ?? `ProveBridge.${o.function.split('::').join('_')}_refines` };
    if (failAll) return { ...base, status: 'failed', reason: why };
    return r.reason ? { ...base, status: r.status, reason: r.reason } : { ...base, status: r.status };
  });
  const provenObs = obs.filter((o) => o.status === 'proven');
  const rustName = crate.name.replace(/-/g, '_'); // the path Rust code uses: `share-math-core` is `share_math_core`
  const leanVer = /version (\d+\.\d+\.\d+)/.exec(check?.lean ?? '')?.[1];
  const verification = {
    lakeBuildExitCode: check?.lakeBuildExitCode ?? null,
    theoremNames: provenObs.map((o) => o.theorem),
    theoremCount: provenObs.length,
    sorryCount: check?.sorryCount ?? 0,
    customAxiomCount: check?.customAxiomCount ?? 0,
    axioms: check?.axioms ?? [],
    sourceSha256,
  };
  return {
    ok: obs.length > 0 && provenObs.length === obs.length && verification.lakeBuildExitCode === 0
      && verification.sorryCount === 0 && verification.customAxiomCount === 0 && lint.errors.length === 0,
    mode: MODE,
    runner: runner === 'docker' ? 'docker' : 'local-unisolated',
    targetDir,
    gitCommit,
    toolchains: {
      charon: translate?.charon ?? null,
      aeneas: check?.aeneasVersion ?? null,
      lean: leanVer ? `leanprover/lean4:v${leanVer}` : null,
      requiresMathlib: true,
      mathlibRev: check?.mathlib ?? null,
      ...(images ? { images } : {}),
    },
    buildConfig: { crateType: 'lib', features, defaultFeatures },
    coverage: {
      scope: 'pure-logic-only',
      translatedFunctions: obligations.map((o) => `${rustName}::${o.function}`),
      wrapperLinks: lint.links.map(({ handler, calls, inlineArithmeticFlagged }) => ({ handler, calls, inlineArithmeticFlagged })),
      wrapperLintErrors: lint.errors,
      outOfScope: [...OUT_OF_SCOPE],
      specsChecked: [...new Set(obligations.map((o) => o.slug))],
    },
    obligations: obs,
    verification,
    proven: provenObs.map((o) => `Aeneas-translated ${rustName}::${o.function} refines ${SPECS[o.spec].spec}${SPECS[o.spec].domain ? ` (${SPECS[o.spec].domain})` : ''} under the Lean 4.36.0 kernel (with Mathlib v4.36.0 in the Aeneas support library)`),
    trusted: [...TRUSTED, ...(check?.modeledExternals ?? []).map((m) => `prove model (packages/prove/src/bridge.mjs) of ${m}`),
      ...provenObs.filter((o) => SPECS[o.spec].domain?.startsWith('for inputs')).map((o) => `Callers of ${rustName}::${o.function} stay inside its stated domain: by reading, not proven`)],
  };
}

/** Exit code for a receipt: 0 all proven, 1 otherwise. */
export const exitCodeFor = (receipt) => (receipt.ok ? 0 : 1);

/**
 * Inputs-only attestation template for `registry/programs/<programId>.json` (registry/program.schema.json,
 * schemaVersion 2). The deployed-program fields (`programId`, `cluster`, `repository.subDir`,
 * `repository.programTarget`, `repository.buildConfig.baseImage`) are left null for the builder; CI derives
 * theorems, counts, digests, axioms and the logic crate's features when it reproduces the run.
 */
export function attestation({ crate, receipt, proofs }) {
  const top = git(crate.root, ['rev-parse', '--show-toplevel']);
  const rel = (p) => (top ? path.relative(top, p).split(path.sep).join('/') || '.' : null);
  const origin = git(crate.root, ['remote', 'get-url', 'origin']);
  return {
    schemaVersion: 2,
    programId: null,
    cluster: null,
    name: crate.name,
    repository: {
      url: origin ? origin.replace(/^git@github\.com:/, 'https://github.com/').replace(/\.git$/, '') : null,
      commit: receipt.gitCommit,
      subDir: null,
      programTarget: null,
      buildConfig: { baseImage: null },
    },
    proof: {
      method: MODE,
      crateDir: rel(crate.root),
      ...(proofs ? { proofPackagePath: rel(path.resolve(proofs)) } : {}),
      refinements: receipt.obligations.map((o) => ({ function: o.function, spec: o.spec })),
    },
    coverage: { outOfScope: [...OUT_OF_SCOPE] },
  };
}

class ToolingError extends Error {}

/** Hash of the Lean sources the check stage trusts, to detect changes made while the crate built. */
function trustedSha(specDirs) {
  const parts = [treeSha256(path.join(PKG, 'lean')), treeSha256(path.join(PKG, 'src'))];
  for (const d of specDirs) {
    for (const e of fs.readdirSync(d)) {
      const stem = e.replace(/\.lean$/, '');
      if (e !== stem && fs.existsSync(path.join(d, stem))) parts.push(treeSha256(d, [e]), treeSha256(path.join(d, stem)));
    }
  }
  return parts.join(',');
}

/**
 * Run the full pipeline. Returns { exitCode, receipt?, error? }. Exit 1: invalid input or a proof did
 * not pass. Exit 2: the toolchain is unavailable. No receipt is produced when input is invalid.
 */
export function proveProgram(dir, { spec, features = [], noDefaultFeatures = false, proofs, runner: requested, specDirs = DEFAULT_SPEC_DIRS,
  wrappers, emitAttestation } = {}) {
  let stage;
  try {
    const crate = discoverCrate(dir);
    const obligations = parseSpecArg(spec);
    const feats = resolveFeatures(features, crate.name);
    if (proofs) {
      const problems = fs.readdirSync(proofs, { withFileTypes: true }).filter((e) => e.isFile()).map((e) => e.name)
        .flatMap((f) => (RESERVED_PROOF_FILES.includes(f) ? [`${f}: this file name is reserved for files prove generates`]
          : lintUserProof(fs.readFileSync(path.join(proofs, f), 'utf8')).map((p) => `${f} ${p}`)));
      if (problems.length) throw new Error(`proof files refused:\n${problems.join('\n')}`);
    }
    const wrapperDir = wrappers ?? [path.join(crate.root, '..', 'anchor')].find((d) => fs.existsSync(d));
    const lint = wrapperDir ? lintWrappers(wrapperDir, crate.name.replace(/-/g, '_')) : { links: [], errors: [] };

    const runner = detectRunner(requested);
    if (!runner) throw new ToolingError('no prove toolchain found; run `lean-solana prove doctor`');
    const images = runner === 'docker' ? { translate: imageDigest(), check: imageDigest() } : undefined;

    stage = fs.mkdtempSync(path.join(os.tmpdir(), 'leansvm-prove-'));
    stageCrate(crate, path.join(stage, 'crate'));
    // The staged tree is exactly what Charon reads (lib-only manifest included).
    const sourceSha256 = treeSha256(path.join(stage, 'crate'));
    fs.mkdirSync(path.join(stage, 'llbc'));
    fs.writeFileSync(path.join(stage, 'obligations.json'), JSON.stringify(obligations));

    const before = runner === 'docker' ? null : trustedSha(specDirs);
    const LLBC = llbcFile(crate.name);
    const translate = runTranslate(runner, { stage, features: feats, defaultFeatures: !noDefaultFeatures, llbc: LLBC });
    const refused = translate.status === 3 && /@@REFUSED@@ (.*)/.exec(translate.out);
    if (refused) throw new Error(`build scripts and proc macros are refused; cargo metadata for ${crate.name} lists: ${refused[1]}`);
    if (before !== null && trustedSha(specDirs) !== before) throw new ToolingError('the trusted Lean sources changed while the crate was translated; refusing to check');
    const hasLlbc = fs.existsSync(path.join(stage, 'llbc', LLBC));
    let check = null;
    if (translate.status === 0 && hasLlbc) {
      const c = runCheck(runner, { stage, llbcName: LLBC, specs: specDirs, proofs: proofs && path.resolve(proofs) });
      if (!c.result) throw new ToolingError(`check stage produced no result:\n${c.out.slice(-3000)}`);
      check = c.result;
    } else if (translate.status === 0) {
      translate.status = 1;
      translate.out += `\nCharon wrote no ${LLBC}`;
    }
    if (check?.stage === 'lean' && check.obligations.some((o) => o.status === 'pending')) throw new ToolingError('check stage left pending obligations');
    const receipt = buildReceipt({ crate, targetDir: crate.root, gitCommit: git(crate.root, ['rev-parse', 'HEAD']), sourceSha256,
      features: feats, defaultFeatures: !noDefaultFeatures, obligations, translate, check, runner, images, lint });
    if (emitAttestation && receipt.ok) {
      fs.writeFileSync(emitAttestation, `${JSON.stringify(attestation({ crate, receipt, proofs }), null, 2)}\n`);
    }
    return { exitCode: exitCodeFor(receipt), receipt };
  } catch (e) {
    return { exitCode: e instanceof ToolingError ? 2 : 1, error: e.message };
  } finally {
    if (stage) fs.rmSync(stage, { recursive: true, force: true });
  }
}

const SETUP_STEPS = {
  wsl: [
    'wsl --install -d Ubuntu            (once, from an admin PowerShell; reboot if asked)',
    'lean-solana prove setup --runner wsl   (runs packages/prove/docker/install.sh inside WSL: ~41 min, ~16 GB)',
  ],
  local: ['lean-solana prove setup --runner local   (runs packages/prove/docker/install.sh: ~41 min, ~16 GB)'],
  docker: [
    'start Docker (Docker Desktop on Windows/macOS)',
    `lean-solana prove setup --runner docker   (builds ${IMAGE} from packages/prove/docker/Dockerfile.aeneas)`,
    `or: lean-solana prove setup --runner docker --image <registry>/${IMAGE}   (pull a pre-warmed image instead)`,
  ],
};

/** Report which runners are ready and the exact steps for the ones that are not. */
export function doctor() {
  const lines = [`node ${process.version} on ${process.platform}`];
  const candidates = process.platform === 'win32' ? ['wsl', 'docker'] : ['local', 'docker'];
  let any = null;
  for (const r of candidates) {
    const ok = detectRunner(r) === r;
    lines.push(`${r.padEnd(6)} ${ok ? 'ready' : 'not set up'}${ok && r !== 'docker' ? ' (unisolated: use docker for crates you did not write)' : ''}`);
    if (ok) any ??= r;
    else lines.push(...SETUP_STEPS[r].map((s) => `         ${s}`));
  }
  lines.push(any ? `prove will use: ${any}` : 'no runner is ready; follow one of the setups above');
  return { exitCode: any ? 0 : 2, text: lines.join('\n') };
}

/** Install the toolchain (wsl/local) or build or pull the image (docker). Streams output. */
export function setup({ runner = process.platform === 'win32' ? 'wsl' : 'local', image } = {}) {
  if (runner === 'docker') {
    const args = image ? ['pull', image] : ['build', '-f', path.join(PKG, 'docker', 'Dockerfile.aeneas'), '-t', IMAGE, path.join(PKG, 'docker')];
    let r = spawnSync('docker', args, { stdio: 'inherit' });
    if (image && r.status === 0) r = spawnSync('docker', ['tag', image, IMAGE], { stdio: 'inherit' });
    return r.status ?? 2;
  }
  const r = bash(runner, fs.readFileSync(path.join(PKG, 'docker', 'install.sh'), 'utf8').replace(/\r/g, ''));
  process.stdout.write(r.out);
  return r.status === 0 ? 0 : 2;
}
