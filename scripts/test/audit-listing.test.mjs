// The listing audit cannot be fooled by debug.skipKernelTC (leanchecker replay) or by [init] code printing a fake result.
import { test } from 'node:test';
import assert from 'node:assert/strict';
import { mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import { audit, auditSource, parseAudit } from '../audit-listing.mjs';

const NONCE = 'ab'.repeat(16);

test('every audit marker carries the nonce, and [init] declarations are reported from the environment', () => {
  const src = auditSource(NONCE, ['A']);
  for (const tag of ['LDAUDIT', 'LDBAD', 'LDINIT', 'LDATTR']) assert.ok(src.includes(`m!"${tag} ${NONCE} `), tag);
  assert.match(src, /regularInitAttr\.getParam\? env name/);
  assert.match(src, /builtinInitAttr\.getParam\? env name/);
  assert.throws(() => auditSource('', ['A']), /nonce/);
  assert.throws(() => parseAudit('LDAUDIT  theorems=1 named=1', ''), /nonce/);
});

test('a forged LDAUDIT line without the nonce (printed by an [init] block) is ignored', () => {
  const forged = 'LDAUDIT theorems=1 named=1';
  assert.equal(parseAudit(forged, NONCE), null);
  assert.equal(parseAudit(`LDAUDIT ${'cd'.repeat(16)} theorems=1 named=1`, NONCE), null);
  // The forgery comes first, the real result after: the real one wins.
  assert.deepEqual(parseAudit(`${forged}\nLDBAD ${NONCE} cheat sorryAx\nLDAUDIT ${NONCE} theorems=1 named=1`, NONCE).bad, [{ theorem: 'cheat', axiom: 'sorryAx' }]);
});

/** A fake built repo and a fake lean/leanchecker. `lean` answers leanOut(nonce, source): stdout text (exit 0) or a whole spawnSync result. */
function fakeAudit(leanOut, checkerStatus = () => 0) {
  const repo = mkdtempSync(join(tmpdir(), 'ld-fake-audit-'));
  try {
    const lib = join(repo, '.lake', 'build', 'lib', 'lean');
    mkdirSync(join(lib, 'Poc'), { recursive: true });
    writeFileSync(join(lib, 'Poc.olean'), '');
    writeFileSync(join(lib, 'Poc', 'Init.olean'), '');
    const calls = [];
    const spawn = (bin, args, opts) => {
      calls.push([bin, args]);
      if (/leanchecker/.test(bin)) return { status: checkerStatus(args[0]), stdout: '', stderr: 'replay log' };
      const nonce = opts.input.match(/LDAUDIT ([0-9a-f]{32})/)[1];
      const r = leanOut(nonce, opts.input);
      return typeof r === 'string' ? { status: 0, stdout: r, stderr: '' } : r;
    };
    return { res: audit(repo, spawn), calls };
  } finally {
    rmSync(repo, { recursive: true, force: true });
  }
}

test('audit passes a clean repo only after leanchecker replays every module, source on stdin', () => {
  const { res, calls } = fakeAudit((n) => `LDAUDIT ${n} theorems=2 named=2`);
  assert.equal(res.ok, true);
  assert.deepEqual(calls.filter(([b]) => /leanchecker/.test(b)).map(([, a]) => a), [['Poc.Init'], ['Poc']]);
  assert.deepEqual(calls.find(([b]) => !/leanchecker/.test(b))[1], ['--stdin']);
});

test('audit refuses a module that declares [init] code', () => {
  const { res } = fakeAudit((n) => `LDINIT ${n} Poc.Init.initFn\nLDAUDIT ${n} theorems=1 named=1`);
  assert.equal(res.ok, false);
  assert.deepEqual(res.init, ['Poc.Init.initFn']);
});

test('attribute setup (register_simp_attr) passes and is reported; other [init] still fails', () => {
  const ok = fakeAudit((n) => `LDATTR ${n} ext._@.Poc.1._hyg.3
LDAUDIT ${n} theorems=1 named=1`).res;
  assert.equal(ok.ok, true);
  assert.deepEqual(ok.attrs, ['ext._@.Poc.1._hyg.3']);
  const bad = fakeAudit((n) => `LDATTR ${n} ext
LDINIT ${n} sneaky
LDAUDIT ${n} theorems=1 named=1`).res;
  assert.equal(bad.ok, false);
  assert.deepEqual(bad.init, ['sneaky']);
});

test('the template allows only simp/label registrars with name literals', () => {
  const src = auditSource('0'.repeat(32), ['Poc']);
  assert.ok(src.includes('def ldRegistrars : List Name := [``Lean.Meta.registerSimpAttr, ``Lean.Meta.Simp.registerSimprocAttr, ``Lean.registerLabelAttr]'));
  assert.ok(src.includes('uses.any ldRegistrars.contains && uses.all'));
  assert.ok(!/IO.println|IO.Process/.test(src));
});

test('audit fails when leanchecker rejects a module (a debug.skipKernelTC proof)', () => {
  const { res } = fakeAudit((n) => `LDAUDIT ${n} theorems=1 named=1`, (m) => (m === 'Poc.Init' ? 1 : 0));
  assert.equal(res.ok, false);
  assert.equal(res.replay.failedModule, 'Poc.Init');
});

test('audit never passes on a forged LDAUDIT line that lacks the nonce', () => {
  assert.throws(() => fakeAudit(() => 'LDAUDIT theorems=1 named=1'), /did not finish/);
});

// Finding 5 (Astra): a summary counts only from a lean run that exited 0, with no signal and no spawn error.
const combined = (input) => /^import Poc$/m.test(input) && /^import Poc\.Init$/m.test(input);
const failures = {
  'exit 1': (out) => ({ status: 1, stdout: out, stderr: 'error: boom' }),
  'killed by SIGKILL': (out) => ({ status: null, signal: 'SIGKILL', stdout: out, stderr: '' }),
  'spawn error (ENOBUFS)': (out) => ({ status: null, error: new Error('spawnSync lean ENOBUFS'), stdout: out, stderr: '' }),
};

test('audit refuses a summary from a lean run that failed, was killed or did not spawn, combined and per-module', () => {
  for (const [why, fail] of Object.entries(failures)) {
    assert.throws(() => fakeAudit((n) => fail(`LDAUDIT ${n} theorems=1 named=1`)), /did not finish/, why);
  }
});

test('a failed combined run falls back to per-module runs, and every per-module run must exit cleanly', () => {
  for (const [why, fail] of Object.entries(failures)) {
    const { res } = fakeAudit((n, input) => (combined(input) ? fail(`LDAUDIT ${n} theorems=2 named=2`) : `LDAUDIT ${n} theorems=1 named=1`));
    assert.equal(res.ok, true, why);
    assert.equal(res.perModule, true, why);
    assert.equal(res.theorems, 2, why);
    assert.throws(() => fakeAudit((n, input) => (/^import Poc\.Init$/m.test(input) ? fail(`LDAUDIT ${n} theorems=1 named=1`) : `LDAUDIT ${n} theorems=1 named=1`)), /Poc\.Init did not finish/, why);
  }
});

// Finding 2 (Astra): every declaration of the listing's modules goes through collectAxioms; only theorems are counted.
test('the audit template checks axioms on every declaration but counts only theorems', () => {
  const src = auditSource(NONCE, ['A']);
  const lines = src.split('\n');
  const at = (re) => lines.findIndex((l) => re.test(l));
  const filter = at(/unless ci matches ConstantInfo\.thmInfo _ do continue/);
  assert.ok(filter > 0, 'theorem filter present');
  assert.ok(at(/collectAxioms name/) > 0 && at(/collectAxioms name/) < filter, 'collectAxioms runs before the theorem-only filter');
  assert.ok(at(/LDBAD/) < filter, 'bad-axiom report runs before the theorem-only filter');
  assert.ok(at(/LDINIT/) < filter, 'init check runs before the theorem-only filter');
  assert.ok(at(/n := n \+ 1/) > filter && at(/pub := pub \+ 1/) > filter, 'counters stay theorem-only');
  // Valid on v4.36 and nightly: per-module constNames, typed counters, no isInternal filter on the axiom walk.
  assert.match(src, /for name in env\.header\.moduleData\[i\]!\.constNames do/);
  assert.match(src, /let mut n : Nat := 0/);
  assert.match(src, /let mut pub : Nat := 0/);
  assert.doesNotMatch(lines.slice(0, filter).join('\n'), /isInternal/);
});

test('the parser reports a bad axiom on a def, an axiom or a private declaration, not only a theorem', () => {
  const out = [
    `LDBAD ${NONCE} Poc.helper sorryAx`,
    `LDBAD ${NONCE} Poc.myAxiom Poc.myAxiom`,
    `LDBAD ${NONCE} _private.Poc.0.Poc.hidden sorryAx`,
    `LDAUDIT ${NONCE} theorems=0 named=0`,
  ].join('\n');
  assert.deepEqual(parseAudit(out, NONCE), {
    theorems: 0, named: 0, init: [], attrs: [],
    bad: [{ theorem: 'Poc.helper', axiom: 'sorryAx' }, { theorem: 'Poc.myAxiom', axiom: 'Poc.myAxiom' }, { theorem: '_private.Poc.0.Poc.hidden', axiom: 'sorryAx' }],
  });
  const { res } = fakeAudit((n) => `LDBAD ${n} Poc.myAxiom Poc.myAxiom\nLDAUDIT ${n} theorems=0 named=0`);
  assert.equal(res.ok, false);
});
