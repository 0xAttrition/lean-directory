#!/usr/bin/env node
// Check stage. Runs inside Linux (WSL, the check container, or a Linux host) and receives only the
// LLBC file: Aeneas -> FunsExternal models -> Expected.lean and Bridge.lean -> `lake build` -> lean/Audit.lean.
// Prints one line `@@PROVE_RESULT@@ <json>` for the host. Never reads the user's crate.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { ALLOWED_AXIOMS, bridgeLean, crateModule, crateNamespace, fillExternals, lakefile, leanName, parseAudit, parseFuns, parseLakeOutput } from './bridge.mjs';
import { searchCounterexamples, withCounterexamples } from './counterexample.mjs';
import { authorSpecDef } from './specs.mjs';

const PKG = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');

function arg(name, fallback) {
  const i = process.argv.indexOf(`--${name}`);
  return i > 0 ? process.argv[i + 1] : fallback;
}

function run(cmd, args, cwd) {
  const r = spawnSync(cmd, args, { cwd, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024 });
  return { status: r.error ? 127 : r.status, out: `${r.stdout ?? ''}${r.stderr ?? ''}${r.error ? r.error.message : ''}` };
}

function copyDir(src, dst) {
  fs.rmSync(dst, { recursive: true, force: true });
  fs.cpSync(src, dst, { recursive: true });
}

function emit(result) {
  process.stdout.write(`\n@@PROVE_RESULT@@ ${JSON.stringify(result)}\n`);
}

/** `[fn(), wall ms]`. */
function timed(fn) {
  const t0 = performance.now();
  const r = fn();
  return [r, Math.round(performance.now() - t0)];
}

/**
 * Independent kernel replay with the toolchain's `leanchecker`. `leanchecker M` replays only M's own
 * declarations and trusts its imports, so every untrusted module is named; one process per module because
 * several modules in one call segfault (exit 139) or run out of memory (SPIKE-CHECKS.md Q4 and G3). Any
 * non-zero exit fails. Skipped (null) unless the build and audit ran.
 */
export function kernelReplay(runFn, ws, modules, { lakeStatus, auditRan }) {
  if (lakeStatus !== 0 || !auditRan) return null;
  for (const m of modules) {
    const r = runFn('lake', ['env', 'leanchecker', m], ws);
    if (r.status !== 0) return { tool: 'leanchecker', ok: false, modules, exitCode: r.status, failedModule: m, log: r.out.slice(-3000) };
  }
  return { tool: 'leanchecker', ok: true, modules, exitCode: 0 };
}

/**
 * Per-obligation verdict from the build, audit and replay results. Pure, so the gates are unit-tested.
 * Proven only when the whole build passed, nothing in it (proof files included, used or not) uses sorry
 * or a custom axiom, this theorem's own statement and axioms passed the audit, and kernel replay passed.
 */
export function certify({ planned, lake, parsed, auditRun, audit, replay }) {
  const globalErrors = parsed.failures.get('*') ?? [];
  const shortOf = (o) => o.theorem.replace(/^ProveBridge\./, '');
  const customAxioms = new Set();
  const axiomsUsed = new Set();
  let sorryCount = parsed.sorryWarnings;
  for (const axs of [...[...audit.values()].map((a) => a.axioms), audit.user ?? []]) {
    axs.forEach((x) => axiomsUsed.add(x));
    if (axs.includes('sorryAx')) sorryCount++;
    axs.filter((x) => !ALLOWED_AXIOMS.includes(x) && x !== 'sorryAx').forEach((x) => customAxioms.add(x));
  }
  const userBad = (audit.user ?? []).filter((x) => !ALLOWED_AXIOMS.includes(x));
  // Author specs: exactly one mention result per author obligation, and none for anything else.
  const refs = audit.refs ?? new Map();
  const authorShorts = new Set(planned.filter((o) => o.status === 'pending' && authorSpecDef(o.slug)).map(shortOf));
  const refsOk = [...refs.keys()].every((s) => authorShorts.has(s)) && [...authorShorts].every((s) => refs.get(s)?.length === 1 && refs.get(s)[0] === true);
  const certifiable = lake.status === 0 && sorryCount === 0 && customAxioms.size === 0 && auditRun?.status === 0 && audit.user !== null
    && replay?.ok === true && refsOk;
  const obligations = planned.map((o) => {
    if (o.status !== 'pending') return o;
    const errs = parsed.failures.get(o.theorem);
    if (errs) return { ...o, status: 'failed', reason: errs.join('\n\n').slice(0, 6000) };
    if (lake.status !== 0) return { ...o, status: 'failed', reason: `not certified: the Lean build failed${globalErrors.length ? `:\n${globalErrors.join('\n\n').slice(0, 3000)}` : ' in another obligation'}` };
    if (userBad.length) return { ...o, status: 'failed', reason: `not certified: a proof or spec file declaration depends on axioms outside the allowed set: ${userBad.join(', ')}` };
    const a = audit.get(shortOf(o));
    if (!a) return { ...o, status: 'failed', reason: `not certified: the audit did not report this theorem\n${(auditRun?.out ?? '').slice(-2000)}` };
    if (!a.same) return { ...o, status: 'failed', reason: 'the theorem statement differs from the trusted expected statement (Expected.lean)' };
    if (authorShorts.has(shortOf(o))) {
      const r = refs.get(shortOf(o)) ?? [];
      if (r.length !== 1) return { ...o, status: 'failed', reason: `not certified: the audit reported ${r.length} mention results for this theorem (expected 1)` };
      if (!r[0]) return { ...o, status: 'failed', reason: `the author spec statement does not mention ${o.function} (author spec mention check)` };
    }
    const bad = a.axioms.filter((x) => !ALLOWED_AXIOMS.includes(x));
    if (bad.length) return { ...o, status: 'failed', reason: `depends on axioms outside the allowed set: ${bad.join(', ')}` };
    if (replay?.ok !== true) return { ...o, status: 'failed', reason: `not certified: kernel replay failed${replay ? ` on ${replay.failedModule} (leanchecker exit ${replay.exitCode}):\n${replay.log}` : ': it did not run'}` };
    if (!refsOk) return { ...o, status: 'failed', reason: 'not certified: the audit reported mention results that do not match the author obligations' };
    if (!certifiable) return { ...o, status: 'failed', reason: 'not certified: the build contains sorry or a custom axiom elsewhere' };
    return { ...o, status: 'proven' };
  });
  return { obligations, sorryCount, customAxiomCount: customAxioms.size, axioms: [...axiomsUsed].sort(), globalErrors };
}

/**
 * `[{ name, text }]` for every entry of the (host-staged) proofs dir. Anything but a regular file is refused:
 * a symlink or directory could carry a file the host lint never read.
 */
export function readProofFiles(dir) {
  return fs.readdirSync(dir, { withFileTypes: true }).map((e) => {
    if (!e.isFile()) throw new Error(`${e.name}: only regular files are allowed in the proofs dir`);
    const fd = fs.openSync(path.join(dir, e.name), fs.constants.O_RDONLY | (fs.constants.O_NOFOLLOW ?? 0));
    try {
      if (!fs.fstatSync(fd).isFile()) throw new Error(`${e.name}: only regular files are allowed in the proofs dir`);
      return { name: e.name, text: fs.readFileSync(fd, 'utf8') };
    } finally {
      fs.closeSync(fd);
    }
  });
}

export function main() {
  const home = arg('home', process.env.LEANSVM_PROVE_HOME ?? path.join(os.homedir(), '.leansvm-prove'));
  const llbc = arg('llbc');
  const obArg = arg('obligations', '[]');
  const obligations = JSON.parse(obArg.startsWith('@') ? fs.readFileSync(obArg.slice(1), 'utf8') : obArg);
  const specDirs = arg('specs', '').split(',').filter(Boolean);
  const proofsDir = arg('proofs');
  const specFile = arg('spec-file');
  const contracts = arg('contracts', '').split(',').filter(Boolean);
  const ws = path.join(home, 'ws');
  const aeneas = path.join(home, 'bin', 'aeneas');

  const aeneasVersion = run(aeneas, ['-version']).out.trim();
  const out = fs.mkdtempSync(path.join(os.tmpdir(), 'leansvm-aeneas-'));
  const [ae, aeneasMs] = timed(() => run(aeneas, ['-backend', 'lean', '-split-files', '-dest', out, llbc]));
  if (ae.status !== 0 || !fs.existsSync(path.join(out, 'Funs.lean'))) {
    return emit({ stage: 'aeneas', aeneasVersion, exitCode: ae.status, log: ae.out.slice(-4000), timings: { aeneasMs, lakeMs: null, auditMs: null, replayMs: null } });
  }

  const funs = fs.readFileSync(path.join(out, 'Funs.lean'), 'utf8');
  const module = crateModule(funs);
  const ns = crateNamespace(funs);
  const defs = parseFuns(funs);

  // One shared warm workspace: on WSL and local runners runner.mjs holds ~/.leansvm-prove/ws.lock (flock)
  // around this whole stage; each Docker container has its own copy.
  const gen = path.join(ws, 'gen');
  fs.rmSync(gen, { recursive: true, force: true });
  // Drop build outputs of earlier runs' crate, proof, Bridge and Expected modules, so an import can only
  // resolve to a module this run builds. The trusted libraries keep their (hash-checked) builds.
  const keep = new Set(['ProveLib', 'VaultSpecs', 'ShareMath', 'AmmMath', 'SvmModel']);
  for (const sub of ['lib/lean', 'ir']) {
    const d = path.join(ws, '.lake', 'build', sub);
    if (fs.existsSync(d)) for (const e of fs.readdirSync(d)) if (!keep.has(e.split('.')[0])) fs.rmSync(path.join(d, e), { recursive: true, force: true });
  }
  fs.mkdirSync(path.join(gen, module), { recursive: true });
  for (const f of ['Types.lean', 'Funs.lean']) fs.copyFileSync(path.join(out, f), path.join(gen, module, f));
  // Aeneas writes the template only when the crate calls std functions it has no model for.
  const tpl = path.join(out, 'FunsExternal_Template.lean');
  let ext;
  try {
    ext = fs.existsSync(tpl)
      ? fillExternals(fs.readFileSync(tpl, 'utf8'), { contracts, typesText: fs.readFileSync(path.join(out, 'Types.lean'), 'utf8') })
      : { text: null, modeled: [], sealed: [], contracts: [] };
    if (contracts.length && !ext.text) throw new Error(`--assume-returns ${contracts.join(', ')}: the crate has no sealed functions`);
  } catch (e) {
    return emit({ stage: 'contracts', aeneasVersion, log: e.message, timings: { aeneasMs, lakeMs: null, auditMs: null, replayMs: null } });
  }
  if (ext.text) fs.writeFileSync(path.join(gen, module, 'FunsExternal.lean'), ext.text);

  fs.mkdirSync(path.join(ws, 'specs'), { recursive: true });
  // Each spec dir holds `<Lib>.lean` plus `<Lib>/` (packages/vault-specs, packages/share-math).
  for (const d of specDirs) {
    for (const entry of fs.readdirSync(d)) {
      if (/^[A-Z]\w*\.lean$/.test(entry) && fs.existsSync(path.join(d, entry.replace(/\.lean$/, '')))) {
        const stem = entry.replace(/\.lean$/, '');
        fs.copyFileSync(path.join(d, entry), path.join(ws, 'specs', entry));
        copyDir(path.join(d, stem), path.join(ws, 'specs', stem));
      }
    }
  }
  copyDir(path.join(PKG, 'lean', 'ProveLib'), path.join(ws, 'lib', 'ProveLib'));

  let userProofs = null;
  fs.rmSync(path.join(ws, 'user'), { recursive: true, force: true });
  if (proofsDir) {
    const files = readProofFiles(proofsDir).filter((f) => /^\w+\.lean$/.test(f.name));
    fs.mkdirSync(path.join(ws, 'user', 'UserProofs'), { recursive: true });
    const theorems = new Set();
    for (const { name: f, text: src } of files) {
      fs.writeFileSync(path.join(ws, 'user', 'UserProofs', f), src);
      // A builder proof is either a plain theorem or a family statement macro (`refines_x <name> <fn> := ...`).
      for (const m of src.matchAll(/^\s*(?:theorem|refines_\w+)\s+(?:UserProofs\.)?(\w+)/gm)) theorems.add(m[1]);
    }
    userProofs = { modules: files.map((f) => `UserProofs.${f.name.replace(/\.lean$/, '')}`), theorems };
  }

  // The author spec file: the host staged the exact bytes it linted and hashed; only that copy arrives here.
  fs.rmSync(path.join(ws, 'custom'), { recursive: true, force: true });
  if (specFile) {
    fs.mkdirSync(path.join(ws, 'custom'), { recursive: true });
    fs.copyFileSync(specFile, path.join(ws, 'custom', 'CustomSpec.lean'));
  }

  const bridge = bridgeLean({ module, ns, defs, obligations, userProofs, modeled: [...ext.modeled, ...ext.contracts.map((c) => c.lean)], customSpec: Boolean(specFile) });
  fs.writeFileSync(path.join(gen, 'Bridge.lean'), bridge.text);
  fs.writeFileSync(path.join(gen, 'Expected.lean'), bridge.expected);
  fs.writeFileSync(path.join(ws, 'lakefile.toml'), lakefile(module, Boolean(userProofs), Boolean(specFile)));

  // Expected first, so nothing a user proof does during its own build can precede it.
  const [lake, lakeMs] = timed(() => {
    const lakeExpected = run('lake', ['build', 'Expected'], ws);
    const lakeBridge = lakeExpected.status === 0 ? run('lake', ['build', 'Bridge'], ws) : { status: 1, out: '' };
    return { status: lakeExpected.status || lakeBridge.status, out: `${lakeExpected.out}\n${lakeBridge.out}` };
  });
  const parsed = parseLakeOutput(lake.out, bridge.ranges);

  // Author obligations also ask Audit.lean whether the statement mentions the function (`short=<Lean name>`).
  const shorts = bridge.planned.filter((o) => o.status === 'pending')
    .map((o) => `${o.theorem.replace(/^ProveBridge\./, '')}${authorSpecDef(o.slug) ? `=${ns}.${leanName(o.function)}` : ''}`);
  const [auditRun, auditMs] = timed(() => (lake.status === 0 && shorts.length
    ? run('lake', ['env', 'lean', '--run', path.join(PKG, 'lean', 'Audit.lean'), ...shorts], ws) : null));
  const audit = auditRun ? parseAudit(auditRun.out) : new Map();

  const auditRan = auditRun !== null;
  const modules = [`${module}.Types`, `${module}.Funs`, ...(ext.text ? [`${module}.FunsExternal`] : []), 'Expected', 'Bridge', ...(userProofs?.modules ?? []), ...(specFile ? ['CustomSpec'] : [])];
  const [replay, replayMs] = timed(() => kernelReplay(run, ws, modules, { lakeStatus: lake.status, auditRan }));
  const verdict = certify({ planned: bridge.planned, lake, parsed, auditRun, audit, replay });
  // Only after every verdict is final: add a counterexample to failed obligations. It reads nothing above
  // and changes no status, count or exit code; any failure in it reads "counterexample search unavailable".
  const obligationsOut = withCounterexamples(verdict.obligations, (failed) => searchCounterexamples({ home, ws, llbc, module, ns, failed }));

  let mathlib = 'unknown';
  try {
    const manifest = JSON.parse(fs.readFileSync(path.join(ws, 'lake-manifest.json'), 'utf8'));
    const m = manifest.packages.find((p) => p.name === 'mathlib');
    mathlib = `${m.inputRev ?? ''}@${m.rev}`.replace(/^@/, '');
  } catch { /* reported as unknown */ }

  emit({
    stage: 'lean',
    module,
    aeneasVersion,
    lean: run('lean', ['--version'], ws).out.trim(),
    mathlib,
    modeledExternals: ext.modeled,
    sealed: ext.sealed,
    contracts: ext.contracts.map((c) => c.rust),
    lakeBuildExitCode: lake.status,
    sorryCount: verdict.sorryCount,
    customAxiomCount: verdict.customAxiomCount,
    axioms: verdict.axioms,
    obligations: obligationsOut,
    globalErrors: verdict.globalErrors.map((e) => e.slice(0, 3000)),
    kernelReplay: replay && { tool: replay.tool, ok: replay.ok, modules: replay.modules, exitCode: replay.exitCode },
    timings: { aeneasMs, lakeMs, auditMs: auditRan ? auditMs : null, replayMs: replay ? replayMs : null },
    log: lake.status === 0 ? '' : lake.out.slice(-6000),
  });
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
