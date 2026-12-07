// REVIEW-053: loop unrolling, Extra facts and callee lemma reuse (prove_helper / prove_refines_np).
// Offline tests run everywhere; the live test needs LEANSVM_PROVE_LIVE=1 (WSL, local runner).
import assert from 'node:assert/strict';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { bridgeLean, helperName, parseLakeOutput } from '../src/bridge.mjs';
import { proveProgram } from '../src/index.mjs';

const LIVE = process.env.LEANSVM_PROVE_LIVE === '1';
const FIX = path.join(path.dirname(fileURLToPath(import.meta.url)), 'fixtures', 'review-053');
const def = (name, body) => `def ${name}\n  (x : U64) :\n  Result U64\n  := do\n  ${body}`;

// F1 (should-fix). Lean 4.36 words the warning "declaration uses `sorry`" (backticks; seen live on the pinned
// toolchain, 6 Dec 2026). parseLakeOutput only matches the old 'sorry' (single quotes), so sorryWarnings is always 0
// and the warning gate is dead. The audit's axiom walk still catches sorry in every obligation and every builder
// proof declaration, but nothing catches a sorry in a Bridge declaration no obligation uses, such as a kept
// prove_helper lemma.
test('review-053 F1: a Lean 4.36 sorry warning (backticks) is counted', () => {
  const out = 'warning: gen/Bridge.lean:12:0: declaration uses `sorry`\nwarning: user/UserProofs/P.lean:3:0: declaration uses `sorry`';
  assert.equal(parseLakeOutput(out, []).sorryWarnings, 2, 'the Lean 4.36 sorry warning is not counted');
  assert.equal(parseLakeOutput('warning: gen/Expected.lean:3:0: declaration uses `sorry`', []).sorryWarnings, 0);
});

// N1 (nit). `helperName` maps `\W` to `_`, so two crate defs can share one lemma name, and a def named `none`
// gets the sentinel `helper_none`. The second prove_helper then fails as "already declared" and is dropped, but
// prove_refines_np still sees the name and drops the other def from the unfold list. Only the fallback saves it.
test('review-053 N1: helper lemma names are distinct per def and never the no-lemma sentinel (now `helper`)', () => {
  assert.notEqual(helperName('a.b_c'), helperName('a_b.c'), 'a.b_c and a_b.c share one prove_helper name');
  assert.notEqual(helperName('none'), 'helper', 'a def must never get the no-lemma sentinel');
});

test('review-053 N1: the bridge never emits two prove_helper commands with the same name', () => {
  const defs = new Map([
    ['m.top', def('m.top', 'let a ← a.b_c x\n  a_b.c a')],
    ['a.b_c', def('a.b_c', 'ok x')],
    ['a_b.c', def('a_b.c', 'ok x')],
  ]);
  const b = bridgeLean({ module: 'M', ns: 'ns', defs, obligations: [{ slug: 'no-panic', function: 'm::top' }] });
  const names = [...b.text.matchAll(/^prove_helper (\S+) :/gm)].map((m) => m[1]);
  assert.equal(new Set(names).size, names.length, `duplicate prove_helper names: ${names.join(', ')}`);
});

// Live guard (passes on the reviewed diff): unrolled loops that index past the array end and a caller that
// overflows through a callee whose lemma failed are not proven; the in-bounds loop and the caller that reuses
// nothing unsafe are. Real Aeneas output for fixtures/review-053/crate.
test('review-053 live: unrolled loops and callee lemmas never prove a panicking function', { skip: !LIVE && 'needs LEANSVM_PROVE_LIVE=1', timeout: 3_600_000 }, () => {
  // One run per panicking function: a failure anywhere in a run blocks every obligation in it.
  const run = (fns) => {
    const r = proveProgram(path.join(FIX, 'crate'), { spec: fns.map((f) => `no-panic=${f}`).join(',') });
    assert.equal(r.error, undefined, r.error);
    return Object.fromEntries(r.receipt.obligations.map((o) => [o.function, o.status]));
  };
  for (const f of ['idx_bad', 'rev_idx_bad', 'top_bad']) assert.notEqual(run([f])[f], 'proven', `${f} panics on some input but was proven`);
  assert.deepEqual(run(['idx', 'top_ok']), { idx: 'proven', top_ok: 'proven' }, 'precondition: the in-bounds loop and the safe caller prove');
});
