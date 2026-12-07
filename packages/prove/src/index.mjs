// `lean-solana prove`: check that plain-Rust logic functions refine a Lean Directory spec.
// Host side: discover and stage the crate, run translate and check stages through a runner, build the receipt.
import { spawnSync } from 'node:child_process';
import { createHash, randomBytes } from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { lintCustomSpec, lintUserProof, RESERVED_PROOF_FILES } from './bridge.mjs';
import { discoverCrate, resolveFeatures, stageCrate, treeSha256 } from './discover.mjs';
import { lintWrappers } from './lint.mjs';
import { moduleFiles, parseModelArg, redirectBody } from './model.mjs';
import { IMAGE, isPinned, llbcFile, LOCAL_IMAGE, PKG, PREBUILT_IMAGE_DIGEST, SEAL_PATTERN, bash, detectRunner, imageDigest, runCheck, runModelTests, runTranslate } from './runner.mjs';
import { NO_PANIC, SPECS, parseSpecArg } from './specs.mjs';

export { parseSpecArg, SPECS } from './specs.mjs';
export { auditAnnotations } from './audit-annotations.mjs';

export const MODE = 'aeneas-core-extract';
export const DEFAULT_SPEC_DIRS = [path.join(PKG, '..', 'vault-specs'), path.join(PKG, '..', 'share-math'), path.join(PKG, '..', 'amm-math'), path.join(PKG, '..', 'svm-model')];
export const DEFAULT_LEAN_DIRS = [path.join(PKG, '..', 'vault-specs', 'VaultSpecs'), path.join(PKG, '..', 'share-math', 'ShareMath'), path.join(PKG, '..', 'amm-math', 'AmmMath'), path.join(PKG, '..', 'svm-model', 'SvmModel')];

export const OUT_OF_SCOPE = ['Anchor macros', 'Borsh deserialization', 'CPI dispatch', 'sBPF compiler'];
// What a "proven" status rests on besides the Lean kernel.
export const TRUSTED = [
  'rustc MIR, Charon LLBC extraction, Aeneas LLBC-to-Lean translation, and the Aeneas Std library models (scalars, Vec, slices, Option, Result)',
  'Anchor account macros, Borsh deserialization, CPI calls, and sBPF compilation',
  'Wrapper argument correspondence between Anchor handlers and pure-logic functions (checked by Rust unit tests and static wrapper lint)',
  'The Lean Directory spec definitions (VaultSpecs, ShareMath, AmmMath, SvmModel) the theorems refer to',
];

/** The trusted line that replaces the Lean Directory spec line in an author run. */
export const authorTrusted = ({ file, sha256 }) =>
  `Author-supplied spec file ${file} (sha256 ${sha256}): written by the crate author, not reviewed by Lean Directory. Read the file to see what was proved.`;

/** What a proven no-panic obligation says. Nothing about the result is claimed. */
export const NO_PANIC_CLAIM = 'returns on every input in the translated model: no panic (overflow that panics, out-of-bounds access, unwrap of None or Err, division by zero) and no endless loop. `as` casts truncate and wrapping_* operations wrap, as in Rust. Nothing is stated about the value it returns';
/** Appended to the claim when the function allocates: the result holds only if each allocation succeeds. */
export const noPanicAllocClause = (allocs) =>
  `. It assumes every heap allocation succeeds (its translation calls ${allocs.join(', ')}): on Solana an allocation past the 32 KiB heap aborts, and an oversized capacity panics`;
/** Trust lines every no-panic receipt carries: what "returns on every input" does not cover. */
export const NO_PANIC_TRUSTED = [
  'Heap allocation is assumed to succeed: the translation models every allocation as succeeding, so Rust\'s capacity-overflow panic and Solana\'s 32 KiB heap running out are not checked. A proven line names each allocating call it found (alloc.* functions and the Std Vec clone, collect and conversion instances, with a placeholder when a heap type is built some other way); an allocation Aeneas erases (Box::new) is not named',
  'Solana runtime limits are not modelled: a function proven to return can still exceed the compute budget, call depth or stack size',
];

/** What a stated contract (--assume-returns) assumes of a sealed function. */
export const CONTRACT_STATES = 'returns on every input: no panic and no endless loop, and the same arguments always give the same value (a function that reads mutable state, such as account data behind a RefCell, a clock or a counter, can break this). Nothing else about the value is used';
export const contractTrusted = (fn) => `Stated contract, not proven: ${fn} ${CONTRACT_STATES}`;
/** A tested model (--model) stands in for the original in the proof; its differential test is evidence only. */
export const modelTrusted = (fn, model, tests) => `Tested model, not proven: the proof replaces the body of ${fn} with a call to ${model}.`
  + ` The crate's ${tests.length === 1 ? 'test' : 'tests'} ${tests.join(', ')} passed on the original source; a test checks the inputs it tries, not every input`;
/** Trusted line for --allow-host-tests. */
export const HOST_TESTS_TRUSTED = 'The model tests ran unisolated on this machine (--allow-host-tests): crate test code ran as the user and could have changed the toolchain the later stages used. A Docker run does not have this gap';
const plural = (n, w) => `${n} ${w}${n === 1 ? '' : 's'}`;

const git = (dir, args) => {
  const r = spawnSync('git', ['-C', dir, ...args], { encoding: 'utf8' });
  return r.status === 0 ? r.stdout.trim() : null;
};

/**
 * Assemble the receipt. `check` is check-stage's JSON (or null when the stage did not run).
 */
export function buildReceipt({ crate, targetDir = crate.root, gitCommit = null, sourceSha256 = crate.sourceSha256, features, defaultFeatures,
  obligations, translate, check, runner, images, lint = { links: [], errors: [] }, timings = {}, customSpec = null, models = [], hostTests = false }) {
  const byFn = new Map((check?.obligations ?? []).map((o) => [o.function, o]));
  const failAll = !check || check.stage !== 'lean';
  const why = translate?.status !== 0 ? `translation failed:\n${(translate?.out ?? '').slice(-3000)}`
    : check?.stage === 'aeneas' ? `aeneas failed:\n${check.log}` : 'the check stage did not report';
  const obs = obligations.map((o) => {
    const r = byFn.get(o.function);
    const base = { function: o.function, spec: o.slug, theorem: r?.theorem ?? `ProveBridge.${o.function.split('::').join('_')}_refines` };
    if (failAll) return { ...base, status: 'failed', reason: why };
    // A counterexample is reported only beside a failure; ok and the exit code never read it.
    const cex = r.status === 'failed' && r.counterexample ? { counterexample: r.counterexample } : {};
    const alloc = r.allocates?.length ? { allocates: r.allocates } : {};
    return r.reason ? { ...base, status: r.status, reason: r.reason, ...cex, ...alloc } : { ...base, status: r.status, ...alloc };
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
    kernelReplay: check?.kernelReplay ?? null,
  };
  const ct = check?.timings ?? {};
  const contracts = check?.contracts ?? [];
  const given = contracts.length || models.length
    ? `, given ${plural(contracts.length, 'stated contract')} and ${plural(models.length, 'tested model')} listed under assumptions` : '';
  return {
    ok: obs.length > 0 && provenObs.length === obs.length && verification.lakeBuildExitCode === 0
      && verification.sorryCount === 0 && verification.customAxiomCount === 0 && lint.errors.length === 0
      && verification.kernelReplay?.ok === true,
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
    buildConfig: { crateType: 'lib', features, defaultFeatures, stagedCrates: crate.crates },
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
    // An author run proves what the author's file states, nothing more: never "refines", never the Lean Directory spec line.
    proven: provenObs.map((o) => `Aeneas-translated ${rustName}::${o.function} ${o.spec === NO_PANIC ? NO_PANIC_CLAIM + (o.allocates ? noPanicAllocClause(o.allocates) : '') : customSpec
      ? `satisfies the author-supplied statement ${o.spec} in ${customSpec.file} (sha256 ${customSpec.sha256.slice(0, 12)})`
      : `refines ${SPECS[o.spec].spec}${SPECS[o.spec].domain ? ` (${SPECS[o.spec].domain})` : ''}`} under the Lean 4.36.0 kernel (with Mathlib v4.36.0 in the Aeneas support library)${given}`),
    trusted: [...(customSpec ? [...TRUSTED.slice(0, 3), authorTrusted(customSpec)] : obligations.every((o) => o.slug === NO_PANIC) ? [...TRUSTED.slice(0, 3), ...NO_PANIC_TRUSTED] : TRUSTED),
      ...(check?.modeledExternals ?? []).map((m) => `prove model (packages/prove/src/bridge.mjs) of ${m}`),
      ...contracts.map((c) => contractTrusted(c)),
      ...(hostTests && models.length ? [HOST_TESTS_TRUSTED] : []),
      ...models.map((m) => modelTrusted(`${rustName}::${m.function}`, m.model, m.tests)),
      ...provenObs.filter((o) => SPECS[o.spec]?.domain?.startsWith('for inputs')).map((o) => `Callers of ${rustName}::${o.function} stay inside its stated domain: by reading, not proven`),
      ...new Set(provenObs.map((o) => SPECS[o.spec]?.trusted).filter(Boolean))],
    // Wall-clock ms per stage; null for a stage that did not run. Not part of any reproduction check.
    timings: { translateMs: timings.translateMs ?? null, aeneasMs: ct.aeneasMs ?? null, lakeMs: ct.lakeMs ?? null, auditMs: ct.auditMs ?? null,
      replayMs: ct.replayMs ?? null, totalMs: timings.totalMs ?? null },
    // Only in a run with --seal, --assume-returns or --model: what the proven lines rest on besides the kernel.
    ...(check?.sealed?.length || contracts.length || models.length ? { assumptions: {
      sealed: check?.sealed ?? [],
      contracts: contracts.map((c) => ({ function: c, states: CONTRACT_STATES })),
      models: models.map((m) => ({ function: `${rustName}::${m.function}`, model: m.model, tests: m.tests })),
    } } : {}),
    // Only in an author run: the file name and sha256 of the exact bytes linted and checked.
    ...(customSpec ? { customSpec: { file: customSpec.file, sha256: customSpec.sha256 } } : {}),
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
export function attestation({ crate, receipt, proofs, specFile }) {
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
      ...(specFile ? { customSpecPath: rel(path.resolve(specFile)) } : {}),
      refinements: receipt.obligations.map((o) => ({ function: o.function, spec: o.spec })),
    },
    coverage: { outOfScope: [...OUT_OF_SCOPE] },
  };
}

class ToolingError extends Error {}

/** Guidance appended to a failed translation when Cargo could not resolve a dependency offline; '' otherwise. */
export const offlineHint = (out) => (/no matching package named|failed to select a version|attempting to make an HTTP request|--offline/.test(out)
  ? '\nprove: registry dependencies are not fetched, because the translate stage runs offline. Keep the logic crate free of'
    + ' registry dependencies (inline the pure logic), or pre-populate the runner\'s cargo cache. Build scripts and proc macros stay refused.'
  : '');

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

/** The bytes of a regular file, read through one descriptor that refuses symlinks. */
function readRegular(file, what) {
  const fd = fs.openSync(file, fs.constants.O_RDONLY | (fs.constants.O_NOFOLLOW ?? 0));
  try {
    if (!fs.fstatSync(fd).isFile() || fs.lstatSync(file).isSymbolicLink()) throw new Error(`${what} must be a regular file, not a link: ${file}`);
    return fs.readFileSync(fd);
  } finally {
    fs.closeSync(fd);
  }
}

/**
 * Read an author spec file once: a regular `.lean` file (no symlinks), linted and hashed from the same
 * bytes. Only these bytes are staged for the check stage; the path is never read again.
 */
export function readSpecFile(specFile) {
  if (!/\.lean$/.test(specFile)) throw new Error(`--spec-file must be a .lean file: ${specFile}`);
  const bytes = readRegular(specFile, '--spec-file');
  const problems = lintCustomSpec(bytes.toString('utf8'));
  if (problems.length) throw new Error(`spec file refused:\n${problems.map((p) => `${path.basename(specFile)} ${p}`).join('\n')}`);
  return { bytes, customSpec: { file: path.basename(specFile), sha256: createHash('sha256').update(bytes).digest('hex') } };
}

/**
 * Run the full pipeline. Returns { exitCode, receipt?, error? }. Exit 1: invalid input or a proof did
 * not pass. Exit 2: the toolchain is unavailable. No receipt is produced when input is invalid.
 * `stages` replaces the runner calls in tests.
 */
export function proveProgram(dir, { spec, features = [], noDefaultFeatures = false, proofs, runner: requested, specDirs = DEFAULT_SPEC_DIRS,
  wrappers, emitAttestation, specFile, seal = [], assumeReturns = [], models: modelArgs = [], allowHostTests = false,
  stages = { detectRunner, runModelTests, runTranslate, runCheck } } = {}) {
  let stage;
  const t0 = performance.now();
  const ms = (t) => Math.round(performance.now() - t);
  try {
    const crate = discoverCrate(dir);
    const obligations = parseSpecArg(spec, { hasSpecFile: specFile !== undefined });
    if (emitAttestation && obligations.some((o) => o.slug === NO_PANIC)) throw new Error('no-panic results are not registry attestations; drop --emit-attestation');
    const feats = resolveFeatures(features, crate.name);
    for (const p of seal) if (!SEAL_PATTERN.test(p)) throw new Error(`bad --seal pattern "${p}": use crate::module::item (see Charon --opaque)`);
    for (const c of assumeReturns) if (!/^[A-Za-z_]\w*(::[A-Za-z_]\w*)+$|^[A-Za-z_]\w*$/.test(c)) throw new Error(`bad --assume-returns path "${c}"`);
    if (assumeReturns.length && !seal.length) throw new Error('--assume-returns states a contract for a sealed function; seal it with --seal');
    const models = modelArgs.map(parseModelArg);
    if (new Set(models.map((m) => m.function)).size !== models.length) throw new Error('--model names the same function twice');
    // A contract on what is being proven (an obligation, a modelled function or its model) would assume the result.
    const proving = new Set([...obligations.map((o) => o.function), ...models.flatMap((m) => [m.function, [...m.function.split('::').slice(0, -1), m.model].join('::')])]);
    for (const c of assumeReturns) if (proving.has(c)) throw new Error(`--assume-returns ${c}: that function is what this run proves (an obligation, a --model function or its model); a contract on it would assume the result`);
    if ((seal.length || models.length) && emitAttestation) throw new Error('results that rest on sealed functions or models are not registry attestations; drop --emit-attestation');
    const author = specFile !== undefined ? readSpecFile(specFile) : null;
    // Every proof file is read once; only these linted bytes are staged for the check stage.
    let proofFiles = null;
    if (proofs) {
      const problems = [];
      proofFiles = fs.readdirSync(proofs, { withFileTypes: true }).flatMap((e) => {
        if (!e.isFile()) { problems.push(`${e.name}: only regular files are allowed in the proofs dir (no symlinks or subdirectories)`); return []; }
        if (RESERVED_PROOF_FILES.includes(e.name)) { problems.push(`${e.name}: this file name is reserved for files prove generates`); return []; }
        const bytes = readRegular(path.join(proofs, e.name), 'proof file');
        problems.push(...lintUserProof(bytes.toString('utf8'), { customSpec: author !== null }).map((p) => `${e.name} ${p}`));
        return [{ name: e.name, bytes }];
      });
      if (problems.length) throw new Error(`proof files refused:\n${problems.join('\n')}`);
    }
    const wrapperDir = wrappers ?? [path.join(crate.root, '..', 'anchor')].find((d) => fs.existsSync(d));
    const lint = wrapperDir ? lintWrappers(wrapperDir, crate.name.replace(/-/g, '_')) : { links: [], errors: [] };

    const runner = stages.detectRunner(requested);
    if (!runner) throw new ToolingError('no prove toolchain found; run `lean-solana prove doctor`');
    const images = runner === 'docker' ? { translate: imageDigest(), check: imageDigest() } : undefined;
    if (models.length && runner !== 'docker' && !allowHostTests) {
      throw new Error('--model runs the crate\'s own tests. On a wsl or local runner they run on this machine without isolation and could change the toolchain the later stages trust. Use --runner docker, or pass --allow-host-tests to accept that (the receipt then says so)');
    }

    stage = fs.mkdtempSync(path.join(os.tmpdir(), 'leansvm-prove-'));
    const { targetRel, stagedCrates } = stageCrate(crate, path.join(stage, 'crate'));
    // The staged tree is exactly what Charon reads (lib-only manifests and the pruned workspace manifest included).
    const sourceSha256 = treeSha256(path.join(stage, 'crate'));
    // --model: the redirected sources go to overlay/, which only Charon reads, after the tests ran on crate/.
    const srcRel = targetRel === '.' ? 'src' : `${targetRel}/src`;
    const patched = new Map();
    for (const m of models) {
      const file = moduleFiles(m.function, srcRel).find((f) => crate.files.includes(f));
      if (!file) throw new Error(`--model ${m.function}: no module file ${moduleFiles(m.function, srcRel).join(' or ')}`);
      patched.set(file, redirectBody(patched.get(file) ?? crate.bytes.get(file).toString('utf8'), file, m));
    }
    for (const [file, text] of patched) {
      fs.mkdirSync(path.dirname(path.join(stage, 'overlay', file)), { recursive: true });
      fs.writeFileSync(path.join(stage, 'overlay', file), text);
    }
    fs.mkdirSync(path.join(stage, 'llbc'));
    fs.writeFileSync(path.join(stage, 'obligations.json'), JSON.stringify(obligations));
    const stagedSpec = author && path.join(stage, 'CustomSpec.lean');
    if (author) fs.writeFileSync(stagedSpec, author.bytes);
    const stagedProofs = proofFiles && path.join(stage, 'proofs');
    if (proofFiles) {
      fs.mkdirSync(stagedProofs);
      for (const f of proofFiles) fs.writeFileSync(path.join(stagedProofs, f.name), f.bytes);
    }

    if (models.length) {
      const nonce = randomBytes(16).toString('hex');
      const mt = stages.runModelTests(runner, { stage, features: feats, defaultFeatures: !noDefaultFeatures, targetRel, models: models.map((m) => m.model), nonce });
      const refusedT = mt.status === 3 && /@@REFUSED@@ (.*)/.exec(mt.out);
      if (refusedT) throw new Error(`build scripts and proc macros are refused; cargo metadata for ${crate.name} lists: ${refusedT[1]}`);
      if (mt.status !== 0) throw new Error(`the model tests failed on the original source:\n${mt.out.slice(-3000)}`);
      const passed = [...mt.out.matchAll(new RegExp(`^@@MODEL_TEST_OK_${nonce}@@ (\\S+) (\\S+)$`, 'gm'))];
      for (const m of models) {
        m.tests = passed.filter(([, model, t]) => model === m.model && t.split('::').at(-1).includes(m.model)).map((x) => x[2]);
        if (!m.tests.length) throw new Error(`--model ${m.function}=${m.model}: no passing test of the crate has ${m.model} in its name; add one that compares the two on many inputs`);
      }
    }
    const before = runner === 'docker' ? null : trustedSha(specDirs);
    const LLBC = llbcFile(crate.name);
    const tt = performance.now();
    // stagedCrates[0] is the target; the rest are path dependencies whose bodies Charon must translate.
    const translate = stages.runTranslate(runner, { stage, features: feats, defaultFeatures: !noDefaultFeatures, llbc: LLBC, targetRel,
      includes: stagedCrates.slice(1).map((c) => c.name.replace(/-/g, '_')), opaque: seal, overlay: patched.size > 0 });
    const translateMs = ms(tt);
    if (translate.status !== 0) translate.out += offlineHint(translate.out);
    const refused = translate.status === 3 && /@@REFUSED@@ (.*)/.exec(translate.out);
    if (refused) throw new Error(`build scripts and proc macros are refused; cargo metadata for ${crate.name} lists: ${refused[1]}`);
    if (before !== null && trustedSha(specDirs) !== before) throw new ToolingError('the trusted Lean sources changed while the crate was translated; refusing to check');
    const hasLlbc = fs.existsSync(path.join(stage, 'llbc', LLBC));
    let check = null;
    if (translate.status === 0 && hasLlbc) {
      const c = stages.runCheck(runner, { stage, llbcName: LLBC, specs: specDirs, proofs: stagedProofs ?? undefined, specFile: stagedSpec ?? undefined, contracts: assumeReturns });
      if (!c.result) throw new ToolingError(`check stage produced no result:\n${c.out.slice(-3000)}`);
      if (c.result.stage === 'contracts') throw new Error(c.result.log);
      check = c.result;
    } else if (translate.status === 0) {
      translate.status = 1;
      translate.out += `\nCharon wrote no ${LLBC}`;
    }
    if (check?.stage === 'lean' && check.obligations.some((o) => o.status === 'pending')) throw new ToolingError('check stage left pending obligations');
    const receipt = buildReceipt({ crate, targetDir: crate.root, gitCommit: git(crate.root, ['rev-parse', 'HEAD']), sourceSha256,
      features: feats, defaultFeatures: !noDefaultFeatures, obligations, translate, check, runner, images, lint, timings: { translateMs, totalMs: ms(t0) },
      customSpec: author?.customSpec ?? null, models, hostTests: allowHostTests && runner !== 'docker' });
    if (emitAttestation && receipt.ok) {
      fs.writeFileSync(emitAttestation, `${JSON.stringify(attestation({ crate, receipt, proofs, specFile }), null, 2)}\n`);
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
    isPinned(IMAGE) ? `lean-solana prove setup --runner docker   (pulls ${IMAGE})`
      : `lean-solana prove setup --runner docker   (builds ${IMAGE} from packages/prove/docker/Dockerfile.aeneas, ~41 min)`,
    `or: lean-solana prove setup --runner docker --image <ref>   (pull an image you trust instead)`,
  ],
};

// The stake-pool case study peaked at 3.1 GB RSS in a 4 GB WSL (SPIKE-CHECKS.md G3); below this a run may be OOM-killed.
export const MIN_AVAILABLE_BYTES = 3 * 1024 ** 3;

/** The `memory:` line (and a warning below MIN_AVAILABLE_BYTES) for `bytes` available; unknown when unparsable. */
export function memoryLines(bytes, where) {
  if (!Number.isFinite(bytes) || bytes <= 0) return [`memory: unknown (${where})`];
  return [`memory: ${(bytes / 1e9).toFixed(1)} GB available (${where})`,
    ...(bytes < MIN_AVAILABLE_BYTES ? ['warning: a prove run can peak near 3 GB; close other programs or the run may be killed for lack of memory'] : [])];
}

/** Report which runners are ready, the memory they have, and the exact steps for the ones that are not. */
export function doctor({ probe, digest = PREBUILT_IMAGE_DIGEST, freemem = os.freemem } = {}) {
  const lines = [`node ${process.version} on ${process.platform}`];
  const candidates = process.platform === 'win32' ? ['wsl', 'docker'] : ['local', 'docker'];
  let any = null;
  for (const r of candidates) {
    const ok = detectRunner(r, probe) === r;
    lines.push(`${r.padEnd(6)} ${ok ? 'ready' : 'not set up'}${ok && r !== 'docker' ? ' (unisolated: use docker for crates you did not write)' : ''}`);
    if (ok) any ??= r;
    else lines.push(...SETUP_STEPS[r].map((s) => `         ${s}`));
  }
  lines.push(digest ? `prebuilt image: ghcr.io/kaylum54/leansvm-prove@${digest}`
    : `prebuilt image: no prebuilt image pinned yet; setup --runner docker builds ${LOCAL_IMAGE} locally`);
  if (any && any !== 'docker') {
    const m = /^(\d+)\s*$/m.exec((probe?.bash ?? bash)(any, "awk '/MemAvailable/{print $2}' /proc/meminfo").out ?? '');
    lines.push(...memoryLines(m ? Number(m[1]) * 1024 : NaN, `${any}, MemAvailable`));
  } else {
    lines.push(...memoryLines(freemem(), 'this host'));
  }
  lines.push(any ? `prove will use: ${any}` : 'no runner is ready; follow one of the setups above');
  return { exitCode: any ? 0 : 2, text: lines.join('\n') };
}

/**
 * Install the toolchain (wsl/local) or get the image (docker): pull `image` when given or when `target` is
 * digest-pinned, else build `target` locally. Streams output.
 */
export function setup({ runner = process.platform === 'win32' ? 'wsl' : 'local', image, target = IMAGE, spawn = spawnSync } = {}) {
  if (runner === 'docker') {
    const docker = (args) => spawn('docker', args, { stdio: 'inherit' });
    const from = image ?? (isPinned(target) ? target : null);
    if (!from) return docker(['build', '-f', path.join(PKG, 'docker', 'Dockerfile.aeneas'), '-t', target, path.join(PKG, 'docker')]).status ?? 2;
    let r = docker(['pull', from]);
    if (r.status === 0 && from !== target) {
      // Docker cannot tag to a digest reference, so a pinned default is selected by env instead.
      if (isPinned(target)) console.log(`pulled ${from}; set LEANSVM_PROVE_IMAGE=${from} to use it`);
      else r = docker(['tag', from, target]);
    }
    return r.status ?? 2;
  }
  const r = bash(runner, fs.readFileSync(path.join(PKG, 'docker', 'install.sh'), 'utf8').replace(/\r/g, ''));
  process.stdout.write(r.out);
  return r.status === 0 ? 0 : 2;
}
