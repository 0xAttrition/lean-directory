// Adversarial review of d0ef4a64 (HOOKS_ACCEPTED, 18 Dec 2026). Each test states what the decision promises: "exactly the
// 8 hooks", named in what the public record says, and usable by the runs that audit these two listings. A failing test is
// a finding. Helpers are copied from audit-listing.test.mjs (it exports none).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { audit, recordReceipt, ALLOWED } from '../audit-listing.mjs';

const hx = (s) => Buffer.from(s, 'utf8').toString('hex');
function v3(text, n) {
  const out = [];
  const count = { LDBAD: 0, LDINIT: 0, LDINITOK: 0, LDMOD: 0, LDDUP: 0, LDAX: 0, LDHOOK: 0, LDHOOKBAD: 0, LDPART: 0 };
  let a = null;
  for (const line of text.split('\n')) {
    const [tag, nonce, ...rest] = line.split(' ');
    if (nonce !== n) { out.push(line); continue; }
    if (tag === 'LDAUDIT') { a = rest.join(' ').match(/theorems=(\d+) named=(\d+)/); continue; }
    count[tag]++;
    if (tag === 'LDMOD') { const [m, root, path] = rest.slice(1).join(' ').split('\t'); out.push(`LDMOD ${n} ${rest[0]} ${hx(m)} ${hx(root)} ${hx(path)}`); }
    else if (tag === 'LDHOOK') out.push(`LDHOOK ${n} ${rest.slice(0, 3).map(hx).join(' ')} ${rest[3]}`);
    else if (tag === 'LDHOOKBAD') out.push(`${tag} ${n} ${rest.join(' ').split('\t').map(hx).join(' ')}`);
    else if (tag === 'LDAX') out.push(`LDAX ${n} -`);
  }
  for (; count.LDAX < Number(a[2]); count.LDAX++) out.push(`LDAX ${n} -`);
  out.push(`LDAUDIT ${n} theorems=${a[1]} named=${a[2]} bad=${count.LDBAD} init=${count.LDINIT} mods=${count.LDMOD} dup=${count.LDDUP} initok=${count.LDINITOK} hook=${count.LDHOOK} hookbad=${count.LDHOOKBAD} part=${count.LDPART}`);
  return out.join('\n');
}
const modLines = (n, mods) => mods.map(([m, c, root, path]) => `LDMOD ${n} ${c ? 1 : 0} ${m}\t${root}\t${path}`).join('\n');
function fakeAudit(leanOut, subject) {
  const repo = mkdtempSync(join(tmpdir(), 'ld-review-hooks-'));
  try {
    const lib = join(repo, '.lake', 'build', 'lib', 'lean');
    mkdirSync(join(lib, 'Poc'), { recursive: true });
    writeFileSync(join(lib, 'Poc.olean'), 'poc');
    writeFileSync(join(lib, 'Poc', 'Init.olean'), 'init');
    const spawn = (bin, _args, opts) => {
      if (/leanchecker/.test(bin)) return { status: 0, stdout: '', stderr: '' };
      const nonce = opts.input.match(/LDAUDIT ([0-9a-f]{32})/)[1];
      return { status: 0, stdout: v3(leanOut(nonce, opts.input, lib), nonce), stderr: '' };
    };
    return audit(repo, spawn, {}, subject);
  } finally {
    rmSync(repo, { recursive: true, force: true });
  }
}

const SHA = 'b271b4cd9c4e62fa1c414496928742a26bd81976';
const LSVM = { repo: 'aeyakovenko/lean-svm', ref: SHA, subdir: '', commit: SHA };
const FMT = 'Lean.PrettyPrinter.mkCombinatorFormatterAttribute';
const PAR = 'Lean.PrettyPrinter.mkCombinatorParenthesizerAttribute';
const TX = ['LeanSVM.Verify.TxForward', ['tacticSvm_tx_step_Dirty_', '«tacticSvm_tx_step_Dirty_Using[_,,]»']];
const CA = ['LeanSVM.Verify.ConstructiveAuto', ['tacticSvm_constructive_tx_Dirty_', '«tacticSvm_constructive_tx_Dirty_Using[_,,]»']];
const parserHook = (n, d, key = 'tactic') => [`LDHOOK ${n} Lean.Parser.parserExtension ${d} ${key} 0`, `LDHOOKBAD ${n} Lean.Parser.parserExtension\t${d}\t${d} names a parser by an expression`];
/** The program's output for lean-svm b271b4c as recorded (the 8 refused hooks), plus `extra(n)` lines in TxForward's block. */
const recorded = (extra = () => []) => (n, _src, lib) => [
  modLines(n, [['Poc.Init', true, lib, join(lib, 'Poc', 'Init.olean')], ['Poc', true, lib, join(lib, 'Poc.olean')]]),
  ...[TX, CA].flatMap(([m, ps], i) => [
    modLines(n, [[m, true, lib, join(lib, `${m}.olean`)]]),
    ...ps.flatMap((p) => parserHook(n, `${m}.${p}`)),
    ...[FMT, PAR].flatMap((x) => [`LDHOOK ${n} ${x} ${x} ${x} 0`, `LDHOOKBAD ${n} ${x}\t${x}\t1 entries of an extension that runs the declarations they name in the importer`]),
    ...(i === 0 ? extra(n) : []),
  ]),
  `LDAUDIT ${n} theorems=1 named=1`,
].join('\n');

test('review 1: an accepted parser registered a second time, under the term category, is a 9th hook and stays refused', () => {
  // Baseline: the recorded 8 pass.
  const base = fakeAudit(recorded(), LSVM);
  assert.equal(base.ok, true);
  assert.equal(base.hookAccepted.length, 8);
  // The same declaration registered again as a `term` parser (or a second scoped entry): the program prints the same
  // LDHOOKBAD line, since the reason does not depend on the category and the line carries no key.
  const d = `${TX[0]}.${TX[1][0]}`;
  const res = fakeAudit(recorded((n) => parserHook(n, d, 'term')), LSVM);
  assert.deepEqual(res.hooks.filter((h) => h.decl === d).map((h) => h.key), ['tactic', 'term']);
  assert.equal(res.hookAccepted.length, 8, `accepted ${res.hookAccepted.length} hooks, the decision names 8`);
  assert.equal(res.ok, false);
});

test('review 2: the kernel-checks record of a run that passed only by decision says so', () => {
  const res = fakeAudit(recorded(), LSVM);
  assert.equal(res.ok, true);
  const { mods: _m, ...rest } = res;
  const receipt = { slug: 'lean-svm', ...LSVM, toolchain: 'leanprover/lean4:v4.36.0', ...rest, allowed: ALLOWED, checkedAt: '2026-12-18T00:00:00.000Z', runId: 1 };
  const listing = { slug: 'lean-svm', version: SHA, repository: { owner: 'aeyakovenko', repo: 'lean-svm' }, install: { lakeRequire: `[[require]]\nname = "lean-svm"\ngit = "https://github.com/aeyakovenko/lean-svm"\nrev = "${SHA}"` } };
  const rec = recordReceipt({}, receipt, 'https://github.com/kaylum54/lean-directory/actions/runs/1', listing)['lean-svm'];
  // What the site and verify-receipts read: today it is a plain policy-5 pass, the same as a listing with no refused hook.
  assert.match(JSON.stringify(rec), /accepted by decision|hookAccepted/, `record: ${JSON.stringify(Object.keys(rec))}`);
});

