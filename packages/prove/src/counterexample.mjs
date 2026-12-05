// Counterexample search for failed obligations (stake-pool family only). It runs in the check stage after every
// verdict is final, on a second Aeneas translation with `-all-computable` in a temporary directory, so the proof
// workspace and its generated modules are never touched. It only adds a `counterexample` field to failed
// obligations; any error ends in "counterexample search unavailable", never in a changed verdict or exit code.
import { spawnSync } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { fileURLToPath } from 'node:url';
import { crateModule, fillExternals, leanName, theoremShort } from './bridge.mjs';
import { SPECS } from './specs.mjs';

export const CEX_BUDGET = 2000;
export const CEX_SEED = 0x5eedcafe;
// The evaluation is bounded by `timeout -k 5 15` (wall) and `prlimit --as` (address space). G1 measured
// VmPeak 7.55 GiB for `lean --run` on the stake-pool crate (an 8 GiB cap aborts it), peak RSS 2.6 GB.
// shortcut: --as bounds virtual size, not RSS; a cgroup cap (systemd-run -p MemoryMax) is the upgrade if a search ever eats memory.
export const CEX_RUN_SECONDS = 15;
export const CEX_AS_BYTES = 10 * 2 ** 30;

const PKG = path.resolve(path.dirname(fileURLToPath(import.meta.url)), '..');
/** Module name of lean/ProveLib/StakePoolCex.lean in the search's own build. */
export const CEX_LIB = 'ProveCexStakePool';
const UNAVAILABLE = 'counterexample search unavailable';

/** The `cex_*` macro for a spec slug, or null when its family has no search. */
export function cexMacro(slug) {
  const m = SPECS[slug]?.macro;
  return m?.startsWith('refines_stake_pool_') ? m.replace(/^refines_/, 'cex_') : null;
}

/**
 * Cex.lean for the failed obligations: one checker per supported obligation and a `main` that prints
 * `@@CEX@@ <short> <json>` for each. Imports only the crate's Funs and the checker library.
 */
export function cexLean({ module, ns, obligations, budget = CEX_BUDGET, seed = CEX_SEED }) {
  const shorts = [];
  const lines = [`import ${module}.Funs`, `import ${CEX_LIB}`, 'open Aeneas Aeneas.Std Result', '', 'namespace ProveCex'];
  for (const o of obligations) {
    const m = cexMacro(o.slug);
    if (!m) continue;
    const short = theoremShort(o.function);
    lines.push(`${m} c_${short} ${ns}.${leanName(o.function)}`);
    shorts.push(short);
  }
  lines.push('end ProveCex', '', 'def main : IO Unit := do',
    ...shorts.map((s) => `  ProveLib.Cex.emit "${s}" (ProveCex.c_${s} ${budget} ${seed})`), '  pure ()', '');
  return { text: lines.join('\n'), shorts };
}

/** `@@CEX@@ <short> <json>` lines -> Map short -> result. Malformed lines are ignored. */
export function parseCex(out) {
  const res = new Map();
  for (const [, short, json] of String(out).matchAll(/^@@CEX@@ (\w+) (.*)$/gm)) {
    let r;
    try { r = JSON.parse(json); } catch { continue; }
    if (typeof r?.found !== 'boolean' || !Number.isInteger(r.tested) || r.tested < 0) continue;
    if (r.found && !['input', 'actual', 'expected'].every((k) => typeof r[k] === 'string')) continue;
    res.set(short, r.found ? { found: true, tested: r.tested, input: r.input, actual: r.actual, expected: r.expected }
      : { found: false, tested: r.tested });
  }
  return res;
}

/** One line for the receipt and the CLI. */
export function formatCex(fn, cex) {
  if (cex.found) return `${fn}(${cex.input}) returned ${cex.actual}, spec says ${cex.expected}`;
  return cex.summary ?? `no counterexample found in ${cex.tested} inputs`;
}

function exec(cmd, args, cwd) {
  const r = spawnSync(cmd, args, { cwd, encoding: 'utf8', maxBuffer: 8 * 1024 * 1024 });
  return { status: r.error ? 127 : r.status, out: `${r.stdout ?? ''}${r.stderr ?? ''}${r.error ? r.error.message : ''}` };
}

const q = (s) => `'${String(s).replace(/'/g, `'\\''`)}'`;

/** Bash that compiles `modules` (dotted names under `dir/src`) into `dir/build`, then runs Cex.lean, both bounded. Runs from `ws`. */
export function cexScript({ dir, modules, seconds = CEX_RUN_SECONDS, asBytes = CEX_AS_BYTES }) {
  const bound = (s) => `timeout -k 5 ${s} prlimit --as=${asBytes} lean -j1`;
  const src = `${dir}/src`;
  const file = (m, ext) => `${m.split('.').join('/')}.${ext}`;
  return [
    'set -e',
    `export LEAN_PATH=${q(`${dir}/build`)}:"$(lake env printenv LEAN_PATH)"`,
    ...modules.flatMap((m) => [`mkdir -p ${q(path.posix.dirname(`${dir}/build/${file(m, 'olean')}`))}`,
      `${bound(120)} --root=${q(src)} -o ${q(`${dir}/build/${file(m, 'olean')}`)} -i ${q(`${dir}/build/${file(m, 'ilean')}`)} ${q(`${src}/${file(m, 'lean')}`)}`]),
    'echo @@CEX_COMPILED@@',
    `exec ${bound(seconds)} --root=${q(src)} --run ${q(`${src}/Cex.lean`)}`,
  ].join('\n');
}

/**
 * Search the failed obligations. Returns Map short -> result ({ found, tested, ... } or { summary }).
 * Never throws; `run(cmd, args, cwd)` is injectable for tests.
 */
export function searchCounterexamples({ home, ws, llbc, module, ns, failed, run = exec, budget, seed, seconds }) {
  const supported = failed.filter((o) => cexMacro(o.slug));
  const res = new Map();
  if (!supported.length) return res;
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'leansvm-cex-'));
  try {
    const out = path.join(dir, 'out');
    const ae = run(path.join(home, 'bin', 'aeneas'), ['-backend', 'lean', '-split-files', '-all-computable', '-dest', out, llbc]);
    if (ae.status !== 0 || !fs.existsSync(path.join(out, 'Funs.lean'))) return res;
    if (crateModule(fs.readFileSync(path.join(out, 'Funs.lean'), 'utf8')) !== module) return res;
    const src = path.join(dir, 'src', module);
    fs.mkdirSync(src, { recursive: true });
    // The checker library is compiled here too, so the workspace's build outputs stay as the proof run left them.
    // It is renamed: Lean looks a package prefix up in the first LEAN_PATH root that has it, so a second
    // `ProveLib/` here would hide the workspace's ProveLib.StakePool.
    fs.copyFileSync(path.join(PKG, 'lean', 'ProveLib', 'StakePoolCex.lean'), path.join(dir, 'src', `${CEX_LIB}.lean`));
    const modules = [CEX_LIB, `${module}.Types`];
    fs.copyFileSync(path.join(out, 'Types.lean'), path.join(src, 'Types.lean'));
    const tpl = path.join(out, 'FunsExternal_Template.lean');
    if (fs.existsSync(tpl)) {
      fs.writeFileSync(path.join(src, 'FunsExternal.lean'), fillExternals(fs.readFileSync(tpl, 'utf8')).text);
      modules.push(`${module}.FunsExternal`);
    }
    fs.copyFileSync(path.join(out, 'Funs.lean'), path.join(src, 'Funs.lean'));
    modules.push(`${module}.Funs`);
    const cex = cexLean({ module, ns, obligations: supported, budget, seed });
    fs.writeFileSync(path.join(dir, 'src', 'Cex.lean'), cex.text);
    const r = run('bash', ['-c', cexScript({ dir, modules, seconds })], ws);
    for (const [k, v] of parseCex(r.out)) res.set(k, v);
    // timeout exits 124 (137 after the KILL); results printed before the deadline are kept.
    if (r.status === 124 || r.status === 137) for (const s of cex.shorts) if (!res.has(s)) res.set(s, { summary: 'counterexample search timed out' });
    return res;
  } catch {
    return res;
  } finally {
    fs.rmSync(dir, { recursive: true, force: true });
  }
}

/**
 * Add `counterexample` to each failed obligation and to nothing else. `search(failed)` returns the Map from
 * `searchCounterexamples`; if it throws, every failed obligation reads "unavailable". Status, reason and
 * every other field are copied unchanged.
 */
export function withCounterexamples(obligations, search) {
  const failed = obligations.filter((o) => o.status === 'failed');
  if (!failed.length) return obligations;
  let found;
  try { found = search(failed); } catch { found = new Map(); }
  return obligations.map((o) => {
    if (o.status !== 'failed') return o;
    const r = found?.get?.(theoremShort(o.function));
    const counterexample = !cexMacro(o.slug) ? { found: false, tested: 0, summary: 'counterexample search is not available for this spec' }
      : !r || r.summary ? { found: false, tested: 0, summary: r?.summary ?? UNAVAILABLE }
        : { ...r, summary: formatCex(o.function, r) };
    return { ...o, counterexample };
  });
}
