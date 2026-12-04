#!/usr/bin/env node
// Check stage. Runs inside Linux (WSL, the check container, or a Linux host) and receives only the
// LLBC file: Aeneas -> FunsExternal models -> Expected.lean and Bridge.lean -> `lake build` -> lean/Audit.lean.
// Prints one line `@@PROVE_RESULT@@ <json>` for the host. Never reads the user's crate.
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { ALLOWED_AXIOMS, bridgeLean, crateModule, crateNamespace, fillExternals, lakefile, parseAudit, parseFuns, parseLakeOutput } from './bridge.mjs';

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

export function main() {
  const home = arg('home', process.env.LEANSVM_PROVE_HOME ?? path.join(os.homedir(), '.leansvm-prove'));
  const llbc = arg('llbc');
  const obArg = arg('obligations', '[]');
  const obligations = JSON.parse(obArg.startsWith('@') ? fs.readFileSync(obArg.slice(1), 'utf8') : obArg);
  const specDirs = arg('specs', '').split(',').filter(Boolean);
  const proofsDir = arg('proofs');
  const ws = path.join(home, 'ws');
  const aeneas = path.join(home, 'bin', 'aeneas');

  const aeneasVersion = run(aeneas, ['-version']).out.trim();
  const out = fs.mkdtempSync(path.join(os.tmpdir(), 'leansvm-aeneas-'));
  const ae = run(aeneas, ['-backend', 'lean', '-split-files', '-dest', out, llbc]);
  if (ae.status !== 0 || !fs.existsSync(path.join(out, 'Funs.lean'))) {
    return emit({ stage: 'aeneas', aeneasVersion, exitCode: ae.status, log: ae.out.slice(-4000) });
  }

  const funs = fs.readFileSync(path.join(out, 'Funs.lean'), 'utf8');
  const module = crateModule(funs);
  const ns = crateNamespace(funs);
  const defs = parseFuns(funs);

  // shortcut: one shared warm workspace, so concurrent runs on the same machine collide; add a lock if that matters.
  const gen = path.join(ws, 'gen');
  fs.rmSync(gen, { recursive: true, force: true });
  // Drop build outputs of earlier runs' crate, proof, Bridge and Expected modules, so an import can only
  // resolve to a module this run builds. The trusted libraries keep their (hash-checked) builds.
  const keep = new Set(['ProveLib', 'VaultSpecs', 'ShareMath', 'AmmMath']);
  for (const sub of ['lib/lean', 'ir']) {
    const d = path.join(ws, '.lake', 'build', sub);
    if (fs.existsSync(d)) for (const e of fs.readdirSync(d)) if (!keep.has(e.split('.')[0])) fs.rmSync(path.join(d, e), { recursive: true, force: true });
  }
  fs.mkdirSync(path.join(gen, module), { recursive: true });
  for (const f of ['Types.lean', 'Funs.lean']) fs.copyFileSync(path.join(out, f), path.join(gen, module, f));
  // Aeneas writes the template only when the crate calls std functions it has no model for.
  const tpl = path.join(out, 'FunsExternal_Template.lean');
  const ext = fs.existsSync(tpl) ? fillExternals(fs.readFileSync(tpl, 'utf8')) : { text: null, modeled: [] };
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
    const files = fs.readdirSync(proofsDir).filter((f) => /^\w+\.lean$/.test(f));
    fs.mkdirSync(path.join(ws, 'user', 'UserProofs'), { recursive: true });
    const theorems = new Set();
    for (const f of files) {
      const src = fs.readFileSync(path.join(proofsDir, f), 'utf8');
      fs.writeFileSync(path.join(ws, 'user', 'UserProofs', f), src);
      // A builder proof is either a plain theorem or a family statement macro (`refines_x <name> <fn> := ...`).
      for (const m of src.matchAll(/^\s*(?:theorem|refines_\w+)\s+(?:UserProofs\.)?(\w+)/gm)) theorems.add(m[1]);
    }
    userProofs = { modules: files.map((f) => `UserProofs.${f.replace(/\.lean$/, '')}`), theorems };
  }

  const bridge = bridgeLean({ module, ns, defs, obligations, userProofs, modeled: ext.modeled });
  fs.writeFileSync(path.join(gen, 'Bridge.lean'), bridge.text);
  fs.writeFileSync(path.join(gen, 'Expected.lean'), bridge.expected);
  fs.writeFileSync(path.join(ws, 'lakefile.toml'), lakefile(module, Boolean(userProofs)));

  // Expected first, so nothing a user proof does during its own build can precede it.
  const lakeExpected = run('lake', ['build', 'Expected'], ws);
  const lakeBridge = lakeExpected.status === 0 ? run('lake', ['build', 'Bridge'], ws) : { status: 1, out: '' };
  const lake = { status: lakeExpected.status || lakeBridge.status, out: `${lakeExpected.out}\n${lakeBridge.out}` };
  const parsed = parseLakeOutput(lake.out, bridge.ranges);
  const globalErrors = parsed.failures.get('*') ?? [];

  const shortOf = (o) => o.theorem.replace(/^ProveBridge\./, '');
  const shorts = bridge.planned.filter((o) => o.status === 'pending').map(shortOf);
  const auditRun = lake.status === 0 && shorts.length
    ? run('lake', ['env', 'lean', '--run', path.join(PKG, 'lean', 'Audit.lean'), ...shorts], ws) : null;
  const audit = auditRun ? parseAudit(auditRun.out) : new Map();

  const customAxioms = new Set();
  const axiomsUsed = new Set();
  let sorryCount = parsed.sorryWarnings;
  for (const axs of [...[...audit.values()].map((a) => a.axioms), audit.user ?? []]) {
    axs.forEach((x) => axiomsUsed.add(x));
    if (axs.includes('sorryAx')) sorryCount++;
    axs.filter((x) => !ALLOWED_AXIOMS.includes(x) && x !== 'sorryAx').forEach((x) => customAxioms.add(x));
  }
  const userBad = (audit.user ?? []).filter((x) => !ALLOWED_AXIOMS.includes(x));
  // Proven only when the whole build passed, nothing in it (proof files included, used or not) uses sorry
  // or a custom axiom, and this theorem's own statement and axioms passed the audit.
  const certifiable = lake.status === 0 && sorryCount === 0 && customAxioms.size === 0 && auditRun?.status === 0 && audit.user !== null;
  const obligationsOut = bridge.planned.map((o) => {
    if (o.status !== 'pending') return o;
    const errs = parsed.failures.get(o.theorem);
    if (errs) return { ...o, status: 'failed', reason: errs.join('\n\n').slice(0, 6000) };
    if (lake.status !== 0) return { ...o, status: 'failed', reason: `not certified: the Lean build failed${globalErrors.length ? `:\n${globalErrors.join('\n\n').slice(0, 3000)}` : ' in another obligation'}` };
    if (userBad.length) return { ...o, status: 'failed', reason: `not certified: a proof file declaration depends on axioms outside the allowed set: ${userBad.join(', ')}` };
    const a = audit.get(shortOf(o));
    if (!a) return { ...o, status: 'failed', reason: `not certified: the audit did not report this theorem\n${(auditRun?.out ?? '').slice(-2000)}` };
    if (!a.same) return { ...o, status: 'failed', reason: 'the theorem statement differs from the trusted expected statement (Expected.lean)' };
    const bad = a.axioms.filter((x) => !ALLOWED_AXIOMS.includes(x));
    if (bad.length) return { ...o, status: 'failed', reason: `depends on axioms outside the allowed set: ${bad.join(', ')}` };
    if (!certifiable) return { ...o, status: 'failed', reason: 'not certified: the build contains sorry or a custom axiom elsewhere' };
    return { ...o, status: 'proven' };
  });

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
    lakeBuildExitCode: lake.status,
    sorryCount,
    customAxiomCount: customAxioms.size,
    axioms: [...axiomsUsed].sort(),
    obligations: obligationsOut,
    globalErrors: globalErrors.map((e) => e.slice(0, 3000)),
    log: lake.status === 0 ? '' : lake.out.slice(-6000),
  });
}

if (process.argv[1] && path.resolve(process.argv[1]) === fileURLToPath(import.meta.url)) main();
