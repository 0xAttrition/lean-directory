import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { checkKeptAssumptions, classify, counts, reasonKind, indexPage, studyPage, build } from '../build-studies.mjs';
import { assumesOf, scrub, toRun } from '../study-run.mjs';

const study = { slug: 's', program: 'P', title: 'T', summary: 'S', spec: 'no-panic', specExplained: 'E', extraction: 'X', trusted: ['t'], notCovered: ['n'], reproduce: 'r', upstream: { repository: 'https://github.com/o/r', commit: 'abcdef1234', license: 'MIT' }, functions: ['a', 'b', 'c', 'd'], panics: { c: 'index 4 or more' } };
const run = { id: 'r1', date: '2026-12-06', proverCommit: 'abc1234', label: 'L', receiptsKept: true, results: [
  { function: 'a', status: 'proven', axioms: ['propext'] },
  { function: 'b', status: 'failed', reason: 'maximum recursion depth has been reached' },
  { function: 'c', status: 'failed', reason: 'Goal: False' },
] };

test('every function lands in exactly one class, with hand-written panic conditions', () => {
  const rows = classify(study, run);
  assert.deepEqual(rows.map((r) => [r.fn, r.cls]), [['a', 'proven'], ['b', 'beyond'], ['c', 'panics'], ['d', 'not-run']]);
  assert.equal(rows[2].text, 'index 4 or more');
  assert.deepEqual(counts(rows), { proven: 1, panics: 1, beyond: 1, 'not-run': 1, total: 4 });
});

test('a function the study says panics can never be shown as proven', () => {
  const bad = { ...run, results: [{ function: 'c', status: 'proven' }] };
  assert.throws(() => classify(study, bad), /c is proven .* but the study says it panics/);
});

test('summary-only runs (no receipts kept) still classify', () => {
  const rows = classify(study, { id: 'old', proven: ['a'] });
  assert.deepEqual(rows.map((r) => r.cls), ['proven', 'beyond', 'panics', 'beyond']);
});

test('failure reasons become plain sentences', () => {
  assert.match(reasonKind('maximum recursion depth has been reached'), /call chain/);
  assert.match(reasonKind('(deterministic) timeout at whnf, maximum number of heartbeats'), /ran out of time/);
  assert.match(reasonKind('scalar_tac failed to prove the goal below'), /arithmetic fact/);
});

test('pages escape their input and carry the honesty line', () => {
  const s = { study: { ...study, program: '<b>P</b>' }, history: [{ run, rows: classify(study, run) }], latest: { run, rows: classify(study, run) } };
  const page = studyPage(s);
  assert.ok(!page.includes('<b>P</b>'));
  assert.match(page, /not requested or reviewed by &lt;b&gt;P&lt;\/b&gt;, and it is not an audit/);
  assert.match(indexPage([s]), /<strong>1<\/strong> \/ 4 proven/);
  assert.ok(!/style="/.test(page) && !/style="/.test(indexPage([s])), 'no inline styles');
});

test('receipts lose local paths before they are published', () => {
  const r = scrub({ targetDir: '/mnt/c/Users/someone/Projects/leansvm/docs/case-studies/x/crate', home: '/root/.leansvm-prove/ws' });
  assert.equal(r.targetDir, 'docs/case-studies/x/crate');
  assert.equal(r.home, '~/.leansvm-prove/ws');
  assert.throws(() => toRun([{ gitCommit: 'aaaaaaa1', obligations: [] }, { gitCommit: 'bbbbbbb2', obligations: [] }], { date: 'd', label: 'l' }), /2 prover commits/);
});

test('the committed study pages match a fresh build', () => {
  assert.doesNotThrow(() => build({ check: true }));
});

// --assume-returns and --model (prover 0.5.3): a result proven under assumptions must carry them to the page.
const GIVEN = ', given 1 stated contract and 1 tested model listed under assumptions';
const assumed = () => ({
  gitCommit: 'abcdef12', obligations: [{ function: 'sig::verify', status: 'proven', theorem: 'T' }],
  verification: { axioms: ['propext'] },
  proven: [`Aeneas-translated c::sig::verify returns ... under the Lean 4.36.0 kernel${GIVEN}`],
  trusted: ['rustc ...', 'Stated contract, not proven: c::h::hash returns on every input: no panic and no endless loop. Nothing about the value it returns is used',
    "Tested model, not proven: the proof replaces the body of c::pk::merklize with a call to merklize_safe. The crate's test t::merklize_safe_matches passed on the original source; a test checks the inputs it tries, not every input"],
  assumptions: { sealed: ['c::h::hash'], contracts: [{ function: 'c::h::hash', states: 's' }], models: [{ function: 'c::pk::merklize', model: 'merklize_safe', tests: ['t::merklize_safe_matches'] }] },
});

test('assumesOf reads the assumptions and refuses a receipt whose lines disagree with them', () => {
  assert.deepEqual(assumesOf(assumed()), { contracts: ['c::h::hash'], models: [{ function: 'c::pk::merklize', model: 'merklize_safe', tests: ['t::merklize_safe_matches'] }] });
  const r1 = assumed(); r1.proven[0] = r1.proven[0].replace(GIVEN, '');
  assert.throws(() => assumesOf(r1), /proven line does not match/);
  const r2 = assumed(); r2.trusted.pop();
  assert.throws(() => assumesOf(r2), /trusted lines and the assumptions block/);
  const r3 = assumed(); r3.assumptions.models = [];
  assert.throws(() => assumesOf(r3), /proven line does not match/);
  const r4 = assumed(); r4.assumptions.models[0].tests = [];
  assert.throws(() => assumesOf(r4), /no passing test/);
  const r5 = assumed(); delete r5.assumptions;
  assert.throws(() => assumesOf(r5), /proven line does not match/);
  const plain = { obligations: [], proven: ['Aeneas-translated c::f returns ...'], trusted: ['rustc'] };
  assert.equal(assumesOf(plain), null);
});

test('toRun carries the assumptions into proven results; the build refuses a run that dropped them', () => {
  const run = toRun([assumed()], { date: '2026-12-06', label: 'l' });
  assert.deepEqual(run.results[0].assumes.contracts, ['c::h::hash']);
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'studies-assume-'));
  fs.writeFileSync(path.join(dir, 'sig__verify.json'), JSON.stringify(assumed()));
  checkKeptAssumptions('s', run, dir);
  const dropped = structuredClone(run); delete dropped.results[0].assumes;
  assert.throws(() => checkKeptAssumptions('s', dropped, dir), /does not carry the assumptions its receipt states/);
  const missing = structuredClone(run); missing.results[0].function = 'sig::other';
  assert.throws(() => checkKeptAssumptions('s', missing, dir), /has none for sig::other/);
});
