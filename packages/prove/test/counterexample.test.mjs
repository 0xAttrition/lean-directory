// Counterexample search (A4): generator, parser, formatter, the never-change-a-verdict wrapper, and the
// bounded search with a stubbed toolchain. No toolchain needed; the live check is in NOTES-R4.md.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { CEX_AS_BYTES, CEX_LIB, cexLean, cexMacro, cexScript, formatCex, parseCex, searchCounterexamples, withCounterexamples } from '../src/counterexample.mjs';
import { buildReceipt, exitCodeFor } from '../src/index.mjs';
import { human } from '../bin/prove.mjs';
import { discoverCrate } from '../src/discover.mjs';
import { parseSpecArg, SPECS } from '../src/specs.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const LIB = path.join(HERE, '..', 'lean', 'ProveLib');
const read = (f) => fs.readFileSync(f, 'utf8').replace(/\r\n/g, '\n');
const CEX_SRC = read(path.join(LIB, 'StakePoolCex.lean'));
const SP_SRC = read(path.join(LIB, 'StakePool.lean'));

const failedOb = (slug, fn) => ({ slug, function: fn, theorem: `ProveBridge.${fn.split('::').join('_')}_refines`, status: 'failed', reason: '⊢ goal' });
const MUT = [failedOb('stake-pool.fee-apply', 'stake_pool_mutants::fee_floor'), failedOb('stake-pool.stake-referral-fee', 'stake_pool_mutants::ref_divisor_1000')];

// ---- generator ----

test('cexMacro: every stake-pool spec maps to a cex macro defined in StakePoolCex.lean; other families have none', () => {
  for (const slug of parseSpecArg('stake-pool').map((o) => o.slug)) {
    const m = cexMacro(slug);
    assert.equal(m, SPECS[slug].macro.replace(/^refines_/, 'cex_'), slug);
    assert.ok(CEX_SRC.includes(`macro "${m.split(' ')[0]}"`), m);
  }
  for (const slug of Object.keys(SPECS).filter((s) => !s.startsWith('stake-pool.'))) assert.equal(cexMacro(slug), null, slug);
});

test('each cex macro tests the same spec expression as its refines statement', () => {
  const block = (src, name) => src.split(/\nset_option hygiene false in\n/).find((b) => b.includes(`macro "${name}"`));
  const norm = (s) => s.replace(/\s+/g, ' ').trim();
  // Statement terms -> the checker's local names.
  const roles = [[/\bp\.epoch_fee\.numerator\.val\b/g, 'num'], [/\bp\.epoch_fee\.denominator\.val\b/g, 'den'],
    [/\bfee\.numerator\.val\b/g, 'num'], [/\bfee\.denominator\.val\b/g, 'den'], [/\bp\.total_lamports\.val\b/g, 'total'],
    [/\bp\.pool_token_supply\.val\b/g, 'supply'], [/\bamt\.val\b/g, 'amt'], [/\bx\.val\b/g, 'x'], [/\$(num|den|pct)\b/g, '$1']];
  const macros = [...SP_SRC.matchAll(/macro "(refines_stake_pool_\w+)"/g)].map((m) => m[1]);
  assert.equal(macros.length, 7);
  for (const name of macros) {
    const stmt = /Option\.map \(fun x => x\.val\) o =\s*([\s\S]*?)\s*⦄/.exec(block(SP_SRC, name))[1];
    const want = norm(roles.reduce((s, [re, to]) => s.replace(re, to), stmt));
    const cex = /ProveLib\.Cex\.check UScalar\.val \(\$f [^\n]*\n\s*\(((?:some \()?ShareMath\.StakePool\.[^)\n]*\)?)\)/.exec(block(CEX_SRC, name.replace(/^refines_/, 'cex_')));
    assert.ok(cex, name);
    assert.equal(norm(cex[1]), want, name);
  }
});

test('cexLean imports only the crate Funs and the checker library, and emits one line per supported obligation', () => {
  const obs = [...MUT, failedOb('token-vault.withdraw', 'token_vault::withdraw')];
  const { text, shorts } = cexLean({ module: 'SplStakePoolCore', ns: 'spl_stake_pool_core', obligations: obs, budget: 7, seed: 9 });
  assert.deepEqual(text.split('\n').filter((l) => l.startsWith('import')), ['import SplStakePoolCore.Funs', `import ${CEX_LIB}`]);
  assert.doesNotMatch(text, /Bridge|Expected|UserProofs|CustomSpec/);
  assert.deepEqual(shorts, ['stake_pool_mutants_fee_floor_refines', 'stake_pool_mutants_ref_divisor_1000_refines']);
  assert.match(text, /^cex_stake_pool_fee_apply c_stake_pool_mutants_fee_floor_refines spl_stake_pool_core\.stake_pool_mutants\.fee_floor$/m);
  assert.match(text, /^cex_stake_pool_referral_fee stake_referral_fee c_stake_pool_mutants_ref_divisor_1000_refines spl_stake_pool_core\.stake_pool_mutants\.ref_divisor_1000$/m);
  assert.match(text, /^ {2}ProveLib\.Cex\.emit "stake_pool_mutants_fee_floor_refines" \(ProveCex\.c_stake_pool_mutants_fee_floor_refines 7 9\)$/m);
  assert.doesNotMatch(text, /token_vault/);
});

test('StakePoolCex.lean holds no sorry, axiom, native_decide or native code hooks, and no proof-side import', () => {
  assert.doesNotMatch(CEX_SRC, /\b(sorry|admit|axiom|native_decide|implemented_by|extern|unsafe)\b/);
  assert.deepEqual(CEX_SRC.split('\n').filter((l) => /^import /.test(l)), ['import ProveLib.StakePool', 'import Lean.Data.Json']);
  // Generic pools only: none of the fixture mutants' trigger values.
  for (const v of ['1001', '2500', '10001', '999998']) assert.ok(!CEX_SRC.includes(v), v);
  // Every random draw stays inside the argument's width: a wider value would wrap in `sc` but not in the spec,
  // and a correct function would read as a counterexample (seen live: a u8 percentage of 817).
  const draw = /def Rng\.draw[\s\S]*?\n\n/.exec(CEX_SRC)[0];
  const cases = draw.split('\n').filter((l) => /^\s*\| /.test(l));
  assert.equal(cases.length, 3);
  for (const c of cases.slice(1)) assert.match(c, /% \((?:min \d+ )?\(?arg\.2 \+ 1\)\)?/, c);
  assert.match(cases[0], /arg\.1\[/);
  assert.match(CEX_SRC, /def u8Pool : List Nat := \[[^\]]*\]/);
  assert.ok(Math.max(...(/def u8Pool : List Nat := \[([^\]]*)\]/.exec(CEX_SRC)[1].split(',').map(Number))) <= 255);
});

// ---- parser and formatter ----

test('parseCex reads well-formed lines and drops malformed ones', () => {
  const out = [
    'noise',
    '@@CEX@@ a {"found":true,"tested":12,"input":"fee=1/3, amt=1","actual":"Some(0)","expected":"Some(1)","extra":1}',
    '@@CEX@@ b {"found":false,"tested":2000}',
    '@@CEX@@ c {not json',
    '@@CEX@@ d {"found":true,"tested":3}',
    '@@CEX@@ e {"found":"yes","tested":3}',
    '@@CEX@@ f {"found":false,"tested":-1}',
    '  @@CEX@@ g {"found":false,"tested":1}',
  ].join('\n');
  const r = parseCex(out);
  assert.deepEqual([...r.keys()], ['a', 'b']);
  assert.deepEqual(r.get('a'), { found: true, tested: 12, input: 'fee=1/3, amt=1', actual: 'Some(0)', expected: 'Some(1)' });
  assert.deepEqual(r.get('b'), { found: false, tested: 2000 });
});

test('formatCex gives both forms', () => {
  assert.equal(formatCex('state::Fee::apply', { found: true, tested: 1, input: 'fee=1/3, amt=1', actual: 'Some(0)', expected: 'Some(1)' }),
    'state::Fee::apply(fee=1/3, amt=1) returned Some(0), spec says Some(1)');
  assert.equal(formatCex('f', { found: false, tested: 2000 }), 'no counterexample found in 2000 inputs');
});

// ---- the search never changes a verdict ----

const OBS = [
  failedOb('stake-pool.fee-apply', 'stake_pool_mutants::fee_floor'),
  { slug: 'stake-pool.deposit', function: 'state::StakePool::calc_pool_tokens_for_deposit', theorem: 'ProveBridge.d', status: 'proven' },
  { slug: 'stake-pool.withdraw', function: 'state::nope', theorem: 'ProveBridge.n', status: 'not-attempted', reason: 'no translated function state.nope' },
  failedOb('token-vault.withdraw', 'token_vault::withdraw'),
];
const strip = (obs) => obs.map(({ counterexample, ...o }) => o);

test('withCounterexamples adds counterexample to failed obligations only, and changes nothing else', () => {
  const found = new Map([['stake_pool_mutants_fee_floor_refines', { found: true, tested: 4, input: 'fee=1/3, amt=1', actual: 'Some(0)', expected: 'Some(1)' }]]);
  const out = withCounterexamples(OBS, () => found);
  assert.deepEqual(strip(out), OBS);
  assert.deepEqual(out.map((o) => 'counterexample' in o), [true, false, false, true]);
  assert.deepEqual(out[0].counterexample, { found: true, tested: 4, input: 'fee=1/3, amt=1', actual: 'Some(0)', expected: 'Some(1)',
    summary: 'stake_pool_mutants::fee_floor(fee=1/3, amt=1) returned Some(0), spec says Some(1)' });
  assert.deepEqual(out[3].counterexample, { found: false, tested: 0, summary: 'counterexample search is not available for this spec' });
});

test('withCounterexamples: a throwing, empty, garbage or timed-out search leaves every verdict as it was', () => {
  const searches = [() => { throw new Error('boom'); }, () => new Map(), () => 'garbage', () => null,
    () => new Map([['stake_pool_mutants_fee_floor_refines', { summary: 'counterexample search timed out' }]])];
  for (const s of searches) {
    const out = withCounterexamples(OBS, s);
    assert.deepEqual(strip(out), OBS);
    assert.equal(out[0].counterexample.found, false);
    assert.match(out[0].counterexample.summary, /^counterexample search (unavailable|timed out)$/);
  }
  assert.equal(withCounterexamples(OBS, () => new Map([['stake_pool_mutants_fee_floor_refines', { found: false, tested: 2000 }]]))[0].counterexample.summary,
    'no counterexample found in 2000 inputs');
  let called = false;
  const proven = OBS.filter((o) => o.status !== 'failed');
  assert.equal(withCounterexamples(proven, () => { called = true; }), proven);
  assert.equal(called, false);
});

test('receipt verdict and exit code are the same whatever the search returns', () => {
  const ob = parseSpecArg('stake-pool.fee-apply=stake_pool_mutants::fee_floor');
  const checkWith = (search) => ({
    stage: 'lean', aeneasVersion: 'a', lean: 'Lean (version 4.36.0)', mathlib: 'm', modeledExternals: [], lakeBuildExitCode: 1,
    sorryCount: 0, customAxiomCount: 0, axioms: [], obligations: withCounterexamples([{ ...ob[0], theorem: 'ProveBridge.t', status: 'failed', reason: '⊢ g' }], search),
  });
  const receipt = (search) => buildReceipt({ crate: discoverCrate(path.join(HERE, 'fixtures', 'feature-crate')), features: [], defaultFeatures: true,
    obligations: ob, translate: { status: 0, charon: 'c' }, check: checkWith(search), runner: 'wsl' });
  const a = receipt(() => new Map([['stake_pool_mutants_fee_floor_refines', { found: true, tested: 1, input: 'i', actual: 'x', expected: 'y' }]]));
  const b = receipt(() => { throw new Error('boom'); });
  const strip2 = (r) => ({ ...r, obligations: strip(r.obligations) });
  assert.deepEqual(strip2(a), strip2(b));
  assert.equal(a.ok, false);
  assert.equal(exitCodeFor(a), 1);
  assert.equal(exitCodeFor(b), 1);
});

// ---- bounded search with a stubbed toolchain ----

test('cexScript bounds every lean process, runs the search under timeout -k 5 15 and prlimit, and quotes paths', () => {
  const s = cexScript({ dir: "/tmp/a b'c", modules: [CEX_LIB, 'M.Types', 'M.Funs'] }).split('\n');
  const leanLines = s.filter((l) => /\blean /.test(l));
  assert.equal(leanLines.length, 4);
  for (const l of leanLines) assert.match(l, new RegExp(`timeout -k 5 \\d+ prlimit --as=${CEX_AS_BYTES} lean -j1 `));
  assert.match(s.at(-1), new RegExp(`^exec timeout -k 5 15 prlimit --as=${CEX_AS_BYTES} lean -j1 --root='/tmp/a b'\\\\''c/src' --run '/tmp/a b'\\\\''c/src/Cex\\.lean'$`));
  assert.match(s[1], /^export LEAN_PATH='\/tmp\/a b'\\''c\/build':"\$\(lake env printenv LEAN_PATH\)"$/);
  assert.match(s.join('\n'), /-o '\/tmp\/a b'\\''c\/build\/M\/Funs\.olean'/);
  assert.ok(CEX_AS_BYTES >= 8 * 2 ** 30, 'G1: lean --run peaks at 7.55 GiB of address space');
});

const FUNS = 'module\npublic import Aeneas\npublic import SplStakePoolCore.Types\nnamespace spl_stake_pool_core\n';
/** A fake toolchain: `aeneas` writes the split files into -dest, `bash` returns `bashResult`. */
function stubRun({ aeneasStatus = 0, funs = FUNS, template = true, bashResult = { status: 0, out: '' }, seen = [] } = {}) {
  return (cmd, args, cwd) => {
    seen.push({ cmd, args, cwd });
    if (cmd.endsWith('aeneas')) {
      const dest = args[args.indexOf('-dest') + 1];
      fs.mkdirSync(dest, { recursive: true });
      fs.writeFileSync(path.join(dest, 'Funs.lean'), funs);
      fs.writeFileSync(path.join(dest, 'Types.lean'), 'types');
      if (template) fs.writeFileSync(path.join(dest, 'FunsExternal_Template.lean'), 'axiom core.result.Result.ok\n  : Nat\n');
      return { status: aeneasStatus, out: '' };
    }
    if (typeof bashResult === 'function') return bashResult(args);
    return bashResult;
  };
}
const search = (run, failed = MUT) => searchCounterexamples({ home: '/h', ws: '/h/ws', llbc: '/x.llbc', module: 'SplStakePoolCore', ns: 'spl_stake_pool_core', failed, run });
const LINE_A = '@@CEX@@ stake_pool_mutants_fee_floor_refines {"found":true,"tested":5,"input":"fee=1/3, amt=1","actual":"Some(0)","expected":"Some(1)"}';

test('searchCounterexamples: computable second translation, files in a temp dir, results parsed, temp dir removed', () => {
  const seen = [];
  let files;
  const run = stubRun({ seen, bashResult: (args) => {
    const dir = /LEAN_PATH='([^']+)\/build'/.exec(args[1])[1];
    files = { cex: read(path.join(dir, 'src', 'Cex.lean')), ext: read(path.join(dir, 'src', 'SplStakePoolCore', 'FunsExternal.lean')),
      lib: read(path.join(dir, 'src', `${CEX_LIB}.lean`)), dir, script: args[1] };
    return { status: 0, out: `${LINE_A}\n@@CEX@@ stake_pool_mutants_ref_divisor_1000_refines {"found":false,"tested":2000}\n` };
  } });
  const r = search(run);
  assert.deepEqual(seen[0].args.slice(0, 4), ['-backend', 'lean', '-split-files', '-all-computable']);
  assert.equal(seen[0].args.at(-1), '/x.llbc');
  assert.equal(seen[1].cwd, '/h/ws');
  assert.equal(r.get('stake_pool_mutants_fee_floor_refines').actual, 'Some(0)');
  assert.deepEqual(r.get('stake_pool_mutants_ref_divisor_1000_refines'), { found: false, tested: 2000 });
  assert.match(files.ext, /^def core\.result\.Result\.ok/m);
  assert.equal(files.lib, CEX_SRC);
  assert.ok(files.script.indexOf(`/${CEX_LIB}.olean`) < files.script.indexOf('/SplStakePoolCore/Types.olean'));
  assert.ok(files.script.indexOf('/FunsExternal.olean') < files.script.indexOf('/Funs.olean'));
  assert.ok(files.dir.startsWith(os.tmpdir()) && !files.dir.includes('/h/ws'));
  assert.equal(fs.existsSync(files.dir), false);
});

test('searchCounterexamples: timeout keeps the lines printed before it and marks the rest timed out', () => {
  for (const status of [124, 137]) {
    const r = search(stubRun({ bashResult: { status, out: `${LINE_A}\n` } }));
    assert.equal(r.get('stake_pool_mutants_fee_floor_refines').found, true);
    assert.deepEqual(r.get('stake_pool_mutants_ref_divisor_1000_refines'), { summary: 'counterexample search timed out' });
  }
});

test('searchCounterexamples: a failed translation, a foreign module, a failing compile or a throwing runner gives no results and does not throw', () => {
  assert.equal(search(stubRun({ aeneasStatus: 2 })).size, 0);
  assert.equal(search(stubRun({ funs: FUNS.replace('SplStakePoolCore.Types', 'Other.Types') })).size, 0);
  assert.equal(search(stubRun({ bashResult: { status: 1, out: 'error: unknown field' } })).size, 0);
  assert.equal(search(() => { throw new Error('spawn'); }).size, 0);
  const seen = [];
  assert.equal(search(stubRun({ seen }), [failedOb('token-vault.withdraw', 'token_vault::withdraw')]).size, 0);
  assert.equal(seen.length, 0, 'no toolchain call when no failed obligation has a search');
});

// ---- hub wiring (phase 2) ----

const receiptWith = (obligations, checkObs) => buildReceipt({ crate: discoverCrate(path.join(HERE, 'fixtures', 'feature-crate')), features: [], defaultFeatures: true,
  obligations, translate: { status: 0, charon: 'c' }, runner: 'wsl',
  check: { stage: 'lean', aeneasVersion: 'a', lean: 'Lean (version 4.36.0)', mathlib: 'm', modeledExternals: [], lakeBuildExitCode: 1,
    sorryCount: 0, customAxiomCount: 0, axioms: [], obligations: checkObs } });

test('buildReceipt carries counterexample on failed obligations only, and human() prints its summary', () => {
  const obs = parseSpecArg('stake-pool.fee-apply=m::a,stake-pool.deposit=m::b,stake-pool.withdraw=m::c,stake-pool.epoch-fee=m::d');
  const found = { found: true, tested: 3, input: 'fee=1/2, amt=1', actual: 'Some(0)', expected: 'Some(1)', summary: 'm::a(fee=1/2, amt=1) returned Some(0), spec says Some(1)' };
  const none = { found: false, tested: 2000, summary: 'no counterexample found in 2000 inputs' };
  const r = receiptWith(obs, [
    { ...obs[0], theorem: 'T.a', status: 'failed', reason: '⊢ g', counterexample: found },
    { ...obs[1], theorem: 'T.b', status: 'failed', reason: '⊢ g', counterexample: none },
    { ...obs[2], theorem: 'T.c', status: 'proven', counterexample: found },
    { ...obs[3], theorem: 'T.d', status: 'not-attempted', reason: 'no translated function m.d', counterexample: found },
  ]);
  assert.deepEqual(r.obligations.map((o) => o.counterexample), [found, none, undefined, undefined]);
  assert.equal(exitCodeFor(r), 1);
  const lines = human(r).split('\n');
  const at = (fn) => lines.findIndex((l) => l.endsWith(` ${fn}`));
  assert.equal(lines[at('m::a') + 1], `    ${found.summary}`);
  assert.equal(lines[at('m::b') + 1], '    no counterexample found in 2000 inputs');
  assert.doesNotMatch(lines[at('m::c') + 1] ?? '', /counterexample|returned/);
});

test('author.* obligations never start a search and read "not available for this spec"', () => {
  const ob = failedOb('author.debit', 'ledger::debit');
  assert.equal(cexMacro('author.debit'), null);
  const seen = [];
  let asked;
  const [out] = withCounterexamples([ob], (f) => { asked = f; return search(stubRun({ seen }), f); });
  assert.deepEqual(asked, [ob]);
  assert.equal(seen.length, 0, 'no toolchain call for an author spec');
  assert.deepEqual(out.counterexample, { found: false, tested: 0, summary: 'counterexample search is not available for this spec' });
});

test('check-stage attaches counterexamples only after certify and replay, and emits that list', () => {
  const src = read(path.join(HERE, '..', 'src', 'check-stage.mjs'));
  const main = src.slice(src.indexOf('export function main'));
  const at = (s) => { const i = main.indexOf(s); assert.ok(i > 0, s); return i; };
  assert.ok(at('kernelReplay(run') < at('certify({') && at('certify({') < at('withCounterexamples(verdict.obligations'));
  assert.match(main, /^ {4}obligations: obligationsOut,$/m);
  assert.equal((main.match(/withCounterexamples\(/g) ?? []).length, 1);
});
