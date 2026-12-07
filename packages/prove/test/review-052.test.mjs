// REVIEW-052: failing tests for 0.5.2 (no-panic proves allocating functions and names each allocation it assumes).
// fixtures/review-052/Funs.lean is real Aeneas output (local runner, 5 Dec 2026) for fixtures/review-052/crate.
// Offline tests run everywhere; the live test needs LEANSVM_PROVE_LIVE=1 (WSL, local runner).
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { bridgeLean, crateModule, crateNamespace, parseFuns } from '../src/bridge.mjs';
import { proveProgram } from '../src/index.mjs';

const LIVE = process.env.LEANSVM_PROVE_LIVE === '1';
const FIX = path.join(path.dirname(fileURLToPath(import.meta.url)), 'fixtures', 'review-052');
const funs = fs.readFileSync(path.join(FIX, 'Funs.lean'), 'utf8');
const plan = (fn) => bridgeLean({ module: crateModule(funs), ns: crateNamespace(funs), defs: parseFuns(funs),
  obligations: [{ slug: 'no-panic', function: fn }] }).planned[0];

// F1. A Vec clone reached through a generic crate helper. The only allocating name in the reachable text is the
// instance `core.clone.CloneallocvecVec` (it unfolds to alloc.vec.CloneVec.clone), which is not under `alloc.`.
// Real output: `m.dup (core.clone.CloneallocvecVec core.clone.CloneU64) v`; dup's body is `corecloneCloneInst.clone x`.
test('review-052 F1: a Vec clone through a generic helper is named as an allocation', () => {
  const p = plan('m::via_generic');
  assert.equal(p.status, 'pending');
  assert.ok(p.allocates?.length, 'm::via_generic clones a Vec (heap allocation) but allocates is empty, so a proven line would claim "returns on every input" with no caveat');
});

// F1. `(0..n).collect::<Vec<u64>>()`: the allocation is the instance `core.iter.traits.collect.FromIteratorVec`.
// Rust aborts here for n large enough (capacity overflow / OOM); Aeneas fails only past usize::MAX elements.
test('review-052 F1: collect() into a Vec is named as an allocation', () => {
  const p = plan('m::collect_range');
  assert.equal(p.status, 'pending');
  assert.ok(p.allocates?.length, 'm::collect_range builds a Vec of n elements but allocates is empty');
});

// Sound today, kept as a guard: derived Clone on a struct with a Vec field, and a crate trait impl, are found.
test('review-052 guard: derived Clone and a crate trait impl that allocate are named', () => {
  assert.deepEqual(plan('m::clone_struct').allocates, ['alloc.vec.CloneVec.clone']);
  assert.deepEqual(plan('m::via_trait').allocates, ['alloc.vec.Vec.with_capacity']);
});

// F2 (nit). Every snake_case alloc.* call is listed as "heap allocation", including calls that never allocate
// (len, index_usize, deref, partial_eq). The proven line then tells the reader to worry about non-allocations.
test('review-052 F2: non-allocating alloc.* calls are not listed as allocations', () => {
  const defs = new Map([['m.first', 'def m.first\n  (v : alloc.vec.Vec Std.U64) :\n  Result Std.Usize\n  := do\n  ok (alloc.vec.Vec.len v)']]);
  const p = bridgeLean({ module: 'M', ns: 'n', defs, obligations: [{ slug: 'no-panic', function: 'm::first' }] }).planned[0];
  assert.equal(p.allocates, undefined, `Vec::len does not allocate, but the receipt would say the function assumes it succeeds: ${p.allocates}`);
});

// F1 live: with a builder proof (the supported --proofs route), m::via_generic is proven and its proven line
// carries no allocation clause, so the receipt reads "returns on every input" for a function that clones a Vec.
test('review-052 F1 live: a proven Vec clone through a generic helper names the allocation', { skip: !LIVE && 'needs LEANSVM_PROVE_LIVE=1', timeout: 3_600_000 }, () => {
  const r = proveProgram(path.join(FIX, 'crate'), { spec: 'no-panic=m::via_generic', proofs: path.join(FIX, 'proofs') });
  assert.equal(r.error, undefined, r.error);
  const o = r.receipt.obligations[0];
  console.log(JSON.stringify({ status: o.status, allocates: o.allocates, proven: r.receipt.proven, reason: o.reason?.slice(0, 1500) }));
  assert.equal(o.status, 'proven', 'precondition: the builder proof should go through');
  assert.match(r.receipt.proven[0], /heap allocation/, 'm::via_generic clones a Vec but its proven line has no allocation caveat');
});
