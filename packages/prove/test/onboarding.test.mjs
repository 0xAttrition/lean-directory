// 0.5.1 onboarding: `--spec no-panic=...`, author specs proved without a proof file, and `prove scaffold`.
// Offline tests run everywhere; LEANSVM_PROVE_LIVE=1 also runs the pipeline on the fixtures and the escrow example.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { parseArgs } from '../bin/prove.mjs';
import { binderNames, bridgeLean, lintCustomSpec, noPanicStatement } from '../src/bridge.mjs';
import { buildReceipt, NO_PANIC_CLAIM, proveProgram, TRUSTED } from '../src/index.mjs';
import { crateModuleName, findSignature, scaffold, scaffoldText } from '../src/scaffold.mjs';
import { parseSpecArg } from '../src/specs.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const NOPANIC = path.join(HERE, 'fixtures', 'no-panic');
const EXAMPLE = path.join(HERE, '..', '..', '..', 'docs', 'examples', 'escrow-claim');
const LIVE = process.env.LEANSVM_PROVE_LIVE === '1';
const tmp = () => fs.mkdtempSync(path.join(os.tmpdir(), 'prove-051-'));

const CLAIM_DEF = `def escrow.claim
  (e : escrow.Escrow) (signer : Array Std.U8 32#usize) :
  Result (core.result.Result escrow.Claimed escrow.ClaimError)
  := do
  ok (core.result.Result.Err escrow.ClaimError.NotRecipient)`;

test('no-panic: --spec parsing', () => {
  // Catches: no-panic mixed with other specs (Expected would import their libs), or accepted without a path.
  assert.deepEqual(parseSpecArg('no-panic=escrow::claim,no-panic=a::b'), [{ slug: 'no-panic', function: 'escrow::claim' }, { slug: 'no-panic', function: 'a::b' }]);
  assert.throws(() => parseSpecArg('no-panic'), /needs =<rust::path>/);
  assert.throws(() => parseSpecArg('no-panic=a::b,token-vault.withdraw'), /cannot mix no-panic/);
  assert.throws(() => parseSpecArg('no-panic=a::b', { hasSpecFile: true }), /--spec-file needs author/);
  assert.throws(() => parseSpecArg('no-panic=a b'), /bad function path/);
});

test('no-panic: the statement takes only the arity from the crate', () => {
  // Catches: crate argument names reaching the statement, where one named like the namespace shadows the function path.
  assert.deepEqual(binderNames(CLAIM_DEF), ['e', 'signer']);
  assert.deepEqual(binderNames('def f\n  (a b : U64) (c : Option (U64 × U64)) :\n  Result U64\n  := do\n  ok a'), ['a', 'b', 'c']);
  assert.deepEqual(binderNames('def zero : Result U64 := do\n  ok 0#u64'), []);
  assert.throws(() => binderNames('def g\n  {T : Type} (x : T) :\n  Result T\n  := do\n  ok x'), /generic/);
  assert.throws(() => binderNames('def h\n  [inst : Foo T] (x : T) :\n  Result T\n  := ok x'), /generic/);
  assert.equal(noPanicStatement('claim_example.escrow.claim', CLAIM_DEF), '∀ x0 x1, _root_.claim_example.escrow.claim x0 x1 ⦃ _ => _root_.True ⦄');
  assert.equal(noPanicStatement('m.zero', 'def zero : Result U64 := do\n  ok 0#u64'), '_root_.m.zero ⦃ _ => _root_.True ⦄');
  const shadow = 'def escrow.claim\n  (claim_example : escrow.Escrow) :\n  Result U64\n  := do\n  ok 0#u64';
  assert.doesNotMatch(noPanicStatement('claim_example.escrow.claim', shadow), /∀ claim_example/);
});

test('no-panic: bridge and Expected state the same generated statement, proved by the shared script', () => {
  // Catches: Expected and Bridge disagreeing (the audit would pass a weaker bridge statement), a missing
  // ProveLib.Common import ("unknown tactic"), or a generic function silently skipped instead of failed.
  const defs = new Map([['escrow.claim', CLAIM_DEF], ['escrow.gen', 'def escrow.gen\n  {T : Type} (x : T) :\n  Result T\n  := ok x']]);
  const b = bridgeLean({ module: 'ClaimExample', ns: 'claim_example', defs,
    obligations: [{ slug: 'no-panic', function: 'escrow::claim' }, { slug: 'no-panic', function: 'escrow::gen' }] });
  const stmt = '∀ x0 x1, _root_.claim_example.escrow.claim x0 x1 ⦃ _ => _root_.True ⦄';
  assert.ok(b.text.includes(`theorem escrow_claim_refines : ${stmt} :=\n  by prove_refines [claim_example.escrow.claim] []\n`));
  assert.ok(b.expected.includes(`theorem escrow_claim_refines : ${stmt} := by sorry`));
  for (const t of [b.text, b.expected]) { assert.match(t, /^import ProveLib\.Common$/m); assert.doesNotMatch(t, /CustomSpec/); }
  assert.deepEqual(b.planned.map((p) => [p.status, Object.hasOwn(p, 'statement')]), [['pending', false], ['failed', false]]);
  assert.match(b.planned[1].reason, /^no-panic: generic functions/);
  const user = bridgeLean({ module: 'ClaimExample', ns: 'claim_example', defs, obligations: [{ slug: 'no-panic', function: 'escrow::claim' }],
    userProofs: { modules: ['UserProofs.P'], theorems: new Set(['escrow_claim_refines']) } });
  assert.ok(user.text.includes(`theorem escrow_claim_refines : ${stmt} :=\n  UserProofs.escrow_claim_refines\n`));
  assert.doesNotMatch(user.expected, /UserProofs/);
});

test('no-panic: receipt wording and trust lines; no registry attestation', () => {
  // Catches: a no-panic pass worded as a refinement, carrying the Lean Directory spec trust line, or emitted as an attestation.
  const r = buildReceipt({ crate: { name: 'no_panic_sample', root: '/x', crates: [] }, sourceSha256: 'a', features: [], defaultFeatures: true,
    obligations: [{ slug: 'no-panic', function: 'ledger::debit_checked' }], translate: { status: 0 }, runner: 'local',
    check: { stage: 'lean', lakeBuildExitCode: 0, sorryCount: 0, customAxiomCount: 0, axioms: [], kernelReplay: { ok: true },
      obligations: [{ function: 'ledger::debit_checked', theorem: 'ProveBridge.ledger_debit_checked_refines', status: 'proven' }] } });
  assert.equal(r.ok, true);
  assert.equal(r.proven[0].includes(NO_PANIC_CLAIM), true);
  assert.doesNotMatch(r.proven[0], /refines|author/);
  assert.deepEqual(r.trusted.slice(0, 3), TRUSTED.slice(0, 3));
  assert.ok(!r.trusted.includes(TRUSTED[3]));
  const out = proveProgram(NOPANIC, { spec: 'no-panic=ledger::zero', emitAttestation: path.join(tmp(), 'a.json'),
    stages: { detectRunner: () => { throw new Error('reached a stage'); } } });
  assert.equal(out.exitCode, 1);
  assert.match(out.error, /not registry attestations/);
});

test('author spec with no proof file: the bridge unfolds the statement and runs the shared script', () => {
  // Catches: the auto proof unfolding a name a proof file could shadow (it must be _root_.CustomSpec), or Expected changing.
  const b = bridgeLean({ module: 'ClaimExample', ns: 'claim_example', defs: new Map([['escrow.claim', CLAIM_DEF]]),
    obligations: [{ slug: 'author.claim', function: 'escrow::claim' }], customSpec: true });
  assert.ok(b.text.includes('theorem escrow_claim_refines : _root_.CustomSpec.claim_spec :=\n  by\n  unfold _root_.CustomSpec.claim_spec\n  prove_refines [claim_example.escrow.claim] [_root_.CustomSpec.claim_spec]\n'));
  assert.ok(b.expected.includes('theorem escrow_claim_refines : _root_.CustomSpec.claim_spec := by sorry'));
  assert.match(b.text, /^import ProveLib\.Common$/m);
});

const SRC = [{ rel: 'src/lib.rs', text: `pub type Pubkey = [u8; 32];
pub mod escrow {
    pub fn claim(e: Escrow, mut signer: Pubkey) -> Result<Claimed, ClaimError> { todo() }
    pub fn split(fun: u64, rest: Vec<(u8, u8)>) -> (u64, u64) { (fun, 0) }
    impl Escrow { pub fn take(&mut self, amount: u64) -> Option<u64> { None } }
    pub fn pat((a, b): (u8, u8)) -> u8 { a }
    pub fn gen<T: Copy>(x: T) -> T where T: Clone { x }
}` }, { rel: 'src/other.rs', text: 'pub fn claim(x: u8) -> u8 { x }' }];

test('scaffold: reads the Rust signature', () => {
  // Catches: a method or tuple pattern scaffolded into a statement that cannot elaborate, or the wrong same-named function.
  assert.equal(crateModuleName('claim_example'), 'ClaimExample');
  assert.equal(crateModuleName('vault-specs-core'), 'VaultSpecsCore');
  assert.throws(() => findSignature(SRC, 'escrow::claim'), /found 2 functions named claim/);
  const one = [SRC[0]];
  assert.deepEqual(findSignature(one, 'escrow::claim'), { file: 'src/lib.rs', params: [{ name: 'e', type: 'Escrow' }, { name: 'signer', type: 'Pubkey' }], ret: 'Result<Claimed, ClaimError>', generic: false });
  assert.deepEqual(findSignature(SRC, 'other::claim').params, [{ name: 'x', type: 'u8' }]);
  assert.deepEqual(findSignature(one, 'escrow::split').params.map((p) => p.name), ['fun_', 'rest']);
  assert.equal(findSignature(one, 'escrow::split').ret, '(u64, u64)');
  assert.deepEqual(findSignature(one, 'escrow::claim', { ns: 'e' }).params.map((p) => p.name), ['e_', 'signer']);
  assert.throws(() => findSignature(one, 'escrow::take'), /method/);
  assert.throws(() => findSignature(one, 'escrow::pat'), /not a plain name/);
  assert.equal(findSignature(one, 'escrow::gen').generic, true);
  assert.throws(() => findSignature(one, 'escrow::nope'), /no fn nope/);
});

test('scaffold: the written spec passes the spec lint for every return shape', () => {
  // Catches: template text tripping the lint (a comment with import, open ... in, #, unsafe, meta) so every scaffold is refused.
  for (const [fn, ret, arm] of [['escrow::claim', 'Result<A, B>', /\| \.Ok v => True/], ['ledger::debit', 'Option<u64>', /\| some v => True/], ['m::f', 'u64', /⦃ r =>\n {6}-- r is/], ['m::z', '()', /⦃ r =>/]]) {
    const { op, text } = scaffoldText({ crateName: 'claim-example', fnPath: fn, sig: { params: [{ name: 'a', type: 'u64' }], ret, generic: false } });
    assert.equal(op, fn.split('::').at(-1));
    assert.deepEqual(lintCustomSpec(text), [], text);
    assert.match(text, /^import ClaimExample\.Funs$/m);
    assert.match(text, new RegExp(`def ${op}_spec : Prop :=\\n {2}∀ a, claim_example\\.${fn.replace('::', '\\.')} a `));
    assert.match(text, arm);
  }
});

test('scaffold: writes the file once and prints the run command; the CLI takes --fn and --out', () => {
  // Catches: overwriting a spec someone already filled in.
  const d = tmp();
  const out = path.join(d, 'claim_spec.lean');
  const r = scaffold(path.join(EXAMPLE, 'crate'), 'escrow::claim', { out });
  assert.equal(r.file, out);
  assert.match(r.command, /--spec-file .*claim_spec\.lean --spec author\.claim=escrow::claim$/);
  fs.writeFileSync(out, 'filled in');
  assert.throws(() => scaffold(path.join(EXAMPLE, 'crate'), 'escrow::claim', { out }), /already exists/);
  assert.equal(fs.readFileSync(out, 'utf8'), 'filled in');
  assert.throws(() => scaffold(path.join(EXAMPLE, 'crate'), 'escrow claim', { out: path.join(d, 'x.lean') }), /--fn needs a Rust path/);
  const o = parseArgs(['scaffold', 'crate', '--fn', 'escrow::claim', '--out', 's.lean']);
  assert.deepEqual([o.positional, o.fn, o.out], [['scaffold', 'crate'], 'escrow::claim', 's.lean']);
});

// ---- live ----
const liveProve = { skip: !LIVE && 'needs LEANSVM_PROVE_LIVE=1', timeout: 3_600_000 };
const brief = (r) => JSON.stringify({ error: r.error, ok: r.receipt?.ok, obligations: r.receipt?.obligations.map((o) => [o.function, o.status, o.reason?.slice(0, 800)]) });

test('live: no-panic proves the guarded function and the zero-argument one, and fails the unchecked subtraction', liveProve, () => {
  const good = proveProgram(NOPANIC, { spec: 'no-panic=ledger::debit_checked,no-panic=ledger::zero' });
  console.log(brief(good));
  assert.equal(good.error, undefined, good.error);
  assert.deepEqual(good.receipt.obligations.map((o) => o.status), ['proven', 'proven']);
  assert.equal(good.receipt.ok, true);
  assert.equal(good.receipt.verification.kernelReplay.ok, true);
  // One failing theorem fails the shared Lean build, so it gets its own run.
  const bad = proveProgram(NOPANIC, { spec: 'no-panic=ledger::debit_unchecked' });
  console.log(brief(bad));
  assert.equal(bad.receipt.obligations[0].status, 'failed');
  assert.match(bad.receipt.obligations[0].reason, /x1.* ≤ .*x0/);
  assert.equal(bad.exitCode, 1);
});

test('live: the escrow example proves with no proof file, the scaffolded spec proves as written, and the double-claim bug fails', liveProve, () => {
  const spec = { spec: 'author.claim=escrow::claim' };
  const ex = proveProgram(path.join(EXAMPLE, 'crate'), { ...spec, specFile: path.join(EXAMPLE, 'claim_spec.lean') });
  console.log(brief(ex));
  assert.equal(ex.receipt?.ok, true, brief(ex));
  const d = tmp();
  scaffold(path.join(EXAMPLE, 'crate'), 'escrow::claim', { out: path.join(d, 'claim_spec.lean') });
  const sc = proveProgram(path.join(EXAMPLE, 'crate'), { ...spec, specFile: path.join(d, 'claim_spec.lean') });
  assert.equal(sc.receipt?.ok, true, brief(sc));
  const mut = path.join(d, 'crate');
  fs.cpSync(path.join(EXAMPLE, 'crate'), mut, { recursive: true });
  const lib = path.join(mut, 'src', 'lib.rs');
  const src = fs.readFileSync(lib, 'utf8').replace(/\r\n/g, '\n');
  const cut = src.replace('        if e.claimed {\n            return Err(ClaimError::AlreadyClaimed);\n        }\n', '');
  assert.notEqual(cut, src);
  fs.writeFileSync(lib, cut);
  const bad = proveProgram(mut, { ...spec, specFile: path.join(EXAMPLE, 'claim_spec.lean') });
  console.log(brief(bad));
  assert.equal(bad.receipt?.ok, false);
  assert.match(bad.receipt.obligations[0].reason, /claimed = false/);
});

test('no-panic: a function that allocates, directly or through a crate helper, is refused (REVIEW-051 F1)', () => {
  // Catches: Vec::with_capacity(n) "proven" no-panic; Aeneas models allocation as succeeding, Rust panics past isize::MAX bytes.
  const defs = new Map([
    ['m.cap', 'def m.cap\n  (n : Std.Usize) :\n  Result (alloc.vec.Vec Std.U64)\n  := do\n  ok (alloc.vec.Vec.with_capacity Std.U64 n)'],
    ['m.outer', 'def m.outer\n  (n : Std.Usize) :\n  Result Std.Usize\n  := do\n  let v ← m.cap n\n  ok n'],
    ['m.plain', 'def m.plain\n  (allocated : Std.U64) :\n  Result Std.U64\n  := do\n  ok allocated'],
  ]);
  const b = bridgeLean({ module: 'M', ns: 'm_ns', defs, obligations: ['m::cap', 'm::outer', 'm::plain'].map((f) => ({ slug: 'no-panic', function: f })) });
  assert.deepEqual(b.planned.map((p) => p.status), ['failed', 'failed', 'pending']);
  assert.match(b.planned[0].reason, /^no-panic: the function allocates/);
  assert.doesNotMatch(b.text + b.expected, /m_cap_refines|m_outer_refines/);
});
