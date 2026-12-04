import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { pathToFileURL } from "node:url";

import {
  AMM_MUTATIONS,
  AMM_THEOREMS,
  CLMM_JS_MUTATIONS,
  CLMM_MUTATIONS,
  CLMM_THEOREMS,
  MAX_SQRT_PRICE_X64,
  MAX_TICK,
  MIN_SQRT_PRICE_X64,
  MIN_TICK,
  Q64,
  amount0Delta,
  amount0DeltaChecked,
  amount1Delta,
  amount1DeltaChecked,
  deltaAmountsForSwap,
  nextSqrtPriceFromInput,
  sqrtPriceAtTick,
  tickAtSqrtPrice,
} from "../src/index.mjs";
import { PKG_ROOT, axiomAudit, checkMutation, lakeBuild, publicTheorems, runLean } from "./lean-harness.mjs";

const CLMM_MODULES = ["SqrtPrice", "ClmmStep", "TickMath"];
const ALL_MODULES = ["ConstantProduct", ...CLMM_MODULES];

function rng(seed) {
  let s = seed;
  return (bits) => {
    let v = 0n;
    for (let i = 0; i < bits; i += 32) {
      s ^= s << 13; s >>>= 0; s ^= s >>> 17; s ^= s << 5; s >>>= 0;
      v = (v << 32n) | BigInt(s);
    }
    return v & ((1n << BigInt(bits)) - 1n);
  };
}

// --- Tick maths ----------------------------------------------------------------

test("exhaustive tick sweep: all 887,273 ticks strictly increase and round-trip through get_tick_at_sqrt_price", () => {
  // Mirrors tick_math.rs tests at raydium-clmm@6d7a0f82: extremes, monotonicity and the tick/price round trip.
  assert.equal(sqrtPriceAtTick(MIN_TICK), MIN_SQRT_PRICE_X64);
  assert.equal(sqrtPriceAtTick(0), Q64);
  assert.equal(sqrtPriceAtTick(MAX_TICK), MAX_SQRT_PRICE_X64);
  let prev = 0n;
  for (let t = MIN_TICK; t <= MAX_TICK; t++) {
    const p = sqrtPriceAtTick(t);
    assert.ok(p > prev, `not strictly increasing at tick ${t}`);
    prev = p;
    if (t < MAX_TICK) assert.equal(tickAtSqrtPrice(p), t, `tickAtSqrtPrice(sqrtPriceAtTick(${t}))`);
    if (t > MIN_TICK) assert.equal(tickAtSqrtPrice(p - 1n), t - 1, `tickAtSqrtPrice(sqrtPriceAtTick(${t}) - 1)`);
  }
  assert.equal(tickAtSqrtPrice(MAX_SQRT_PRICE_X64 - 1n), MAX_TICK - 1);
  assert.throws(() => tickAtSqrtPrice(MAX_SQRT_PRICE_X64), RangeError);
  assert.throws(() => tickAtSqrtPrice(MIN_SQRT_PRICE_X64 - 1n), RangeError);
  assert.throws(() => sqrtPriceAtTick(MAX_TICK + 1), RangeError);
  assert.throws(() => sqrtPriceAtTick(1.5), TypeError);
});

// Expected values produced by Raydium's own tick_math.rs (see scripts/tick-oracle/main.rs).
const ORACLE = JSON.parse(fs.readFileSync(path.join(PKG_ROOT, "test/fixtures/tick-oracle.json"), "utf8"));
const at = (f, x) => { try { return f(x); } catch { return null; } };
function oracleMismatches(mod) {
  return ORACLE.rows.filter(([t, p, t0, t1]) =>
    mod.sqrtPriceAtTick(t) !== BigInt(p) ||
    at(mod.tickAtSqrtPrice, BigInt(p)) !== t0 ||
    at(mod.tickAtSqrtPrice, BigInt(p) - 1n) !== t1).length;
}

test("Rust oracle fixture: JS port matches get_sqrt_price_at_tick and get_tick_at_sqrt_price on every row", async () => {
  assert.match(ORACLE.source, /raydium-clmm@6d7a0f82d2f293c553c69aaf943377367c6c4cc6/);
  const ticks = new Set(ORACLE.rows.map((r) => r[0]));
  for (let k = 0; k < 19; k++) for (const t of [2 ** k - 1, 2 ** k, 2 ** k + 1]) assert.ok(ticks.has(t) && ticks.has(-t), `±${t}`);
  for (const t of [MIN_TICK, MIN_TICK + 1, MAX_TICK - 1, MAX_TICK]) assert.ok(ticks.has(t));
  assert.equal(oracleMismatches(await import("../src/clmm.mjs")), 0);
});

for (const m of CLMM_JS_MUTATIONS) {
  test(`JS mutation ${m.id}: an unmutated copy matches the oracle, the mutated copy does not`, async () => {
    const run = async (text) => {
      const dir = fs.mkdtempSync(path.join(os.tmpdir(), "amm-js-"));
      for (const f of fs.readdirSync(path.join(PKG_ROOT, "src"))) fs.copyFileSync(path.join(PKG_ROOT, "src", f), path.join(dir, f));
      fs.writeFileSync(path.join(dir, path.basename(m.file)), text);
      return oracleMismatches(await import(pathToFileURL(path.join(dir, path.basename(m.file))).href));
    };
    const src = fs.readFileSync(path.join(PKG_ROOT, m.file), "utf8");
    assert.equal(src.split(m.original).length, 2, `${m.original} must occur once in ${m.file}`);
    assert.equal(await run(src), 0, "positive control");
    assert.ok(await run(src.replace(m.original, m.mutated)) > 0, "fixture did not catch the mutation");
  });
}

test("Lean sqrtPriceAtTick matches the Rust oracle on every ±2^k, neighbour and extreme row plus a stride sample", () => {
  const special = new Set([MIN_TICK, MIN_TICK + 1, MIN_TICK + 2, -1, 0, 1, MAX_TICK - 2, MAX_TICK - 1, MAX_TICK]);
  for (let k = 0; k < 19; k++) for (const t of [2 ** k - 1, 2 ** k, 2 ** k + 1]) { special.add(t); special.add(-t); }
  const rows = ORACLE.rows.filter(([t], i) => special.has(t) || i % 50 === 0);
  const guard = ([t, p]) => `#guard sqrtPriceAtTick (${t}) = ${p}`;
  const script = (rs) => ["import AmmMath", "open AmmMath.TickMath", ...rs.map(guard)].join("\n");
  assert.ok(rows.length >= 200, `only ${rows.length} rows`);
  lakeBuild();
  const ok = runLean("--stdin", script(rows));
  assert.equal(ok.status, 0, ok.out);
  assert.doesNotMatch(ok.out, /error/);
  // Negative control: a wrong expected value must fail the same invocation.
  const [t, p] = rows[1];
  const bad = runLean("--stdin", script([[t, String(BigInt(p) + 1n)]]));
  assert.notEqual(bad.status, 0);
  assert.match(bad.out, new RegExp(`error: Expression\\s+decide \\(sqrtPriceAtTick \\(${t}\\)`));
});

test("tick_round_down vectors from tick_math.rs", () => {
  for (const t of [-28861, 28861]) {
    const p = sqrtPriceAtTick(t);
    assert.equal(tickAtSqrtPrice(p), t);
    assert.equal(tickAtSqrtPrice(p + 1n), t);
    assert.equal(tickAtSqrtPrice(sqrtPriceAtTick(t + 1) - 1n), t);
    assert.equal(tickAtSqrtPrice(p - 1n), t - 1);
  }
});

// --- Mirror of every CLMM theorem on sampled inputs ----------------------------

test("JS mirror satisfies every SqrtPrice and ClmmStep theorem on 3000 sampled cases", () => {
  const r = rng(0xc1a3);
  for (let i = 0; i < 3000; i++) {
    const bits = [16, 64, 96, 127][i % 4];
    const ps = [r(bits) | 1n, r(bits) | 1n, r(bits) | 1n].sort((a, b) => (a < b ? -1 : a > b ? 1 : 0));
    const [pa, pm, pb] = ps;
    const L = r(bits);

    const c0 = amount0DeltaChecked(L, pa, pb, true);
    const s0 = amount0Delta(L, pa, pb, true);
    assert.equal(c0, s0 < Q64 ? s0 : null, "amount0_delta_checked_exact");
    const s1 = amount1Delta(L, pa, pb, false);
    assert.equal(amount1DeltaChecked(L, pa, pb, false), s1 < Q64 ? s1 : null, "amount1_delta_checked_exact");

    assert.ok(amount0Delta(L, pa, pb, false) <= s0 && s1 <= amount1Delta(L, pa, pb, true),
      "add_then_remove_liquidity_no_profit");
    assert.ok(amount0Delta(L, pa, pm, false) + amount0Delta(L, pm, pb, false) <= amount0Delta(L, pa, pb, false) &&
      amount1Delta(L, pa, pm, false) + amount1Delta(L, pm, pb, false) <= s1, "split_range_payout_le_unsplit");

    const zf = deltaAmountsForSwap(pa, pb, L, true);
    const of = deltaAmountsForSwap(pa, pb, L, false);
    assert.ok(L * Q64 * (pb - pa) <= zf.amountIn * pa * pb && L * (pb - pa) <= of.amountIn * Q64,
      "swap_step_amount_in_rounds_up");
    assert.ok(zf.amountOut * Q64 <= L * (pb - pa) && of.amountOut * pa * pb <= L * Q64 * (pb - pa),
      "swap_step_amount_out_rounds_down");

    const P = MIN_SQRT_PRICE_X64 + r(bits) % (MAX_SQRT_PRICE_X64 - MIN_SQRT_PRICE_X64);
    const Lp = r(bits) | 1n;
    const a = r(Math.min(bits, 64));
    const down = nextSqrtPriceFromInput(P, Lp, a, true);
    assert.ok(Lp * Q64 * P <= down * (Lp * Q64 + a * P), "swap_step_next_sqrt_price_favors_pool (zero for one)");
    assert.ok(deltaAmountsForSwap(down, P, Lp, true).amountIn <= a, "swap_step_input_within_budget (zero for one)");
    let up;
    try { up = nextSqrtPriceFromInput(P, Lp, a, false); } catch { continue; } // u128 overflow is rejected on chain
    assert.ok(P <= up && (up - P) * Lp <= a * Q64, "swap_step_next_sqrt_price_favors_pool (one for zero)");
    assert.ok(deltaAmountsForSwap(P, up, Lp, false).amountIn <= a, "swap_step_input_within_budget (one for zero)");
  }
});

test("CLMM functions reject values outside the unsigned domain", () => {
  for (const v of [-1n, 1, "1", null, 1n << 128n]) {
    assert.throws(() => amount0Delta(v, 1n, 2n, true));
    assert.throws(() => amount1Delta(1n, v, 2n, true));
    assert.throws(() => nextSqrtPriceFromInput(Q64, v, 1n, true));
    assert.throws(() => tickAtSqrtPrice(v));
  }
  assert.throws(() => nextSqrtPriceFromInput(Q64, 1n, Q64, true), RangeError, "amount above u64");
  assert.throws(() => nextSqrtPriceFromInput(Q64, 0n, 1n, true), RangeError);
  assert.throws(() => amount0Delta(1n, 0n, 2n, true), RangeError);
  assert.equal(amount0DeltaChecked(1n, 0n, 2n, true), null, "ZeroSqrtPrice");
  assert.equal(amount1DeltaChecked((1n << 128n) - 1n, 0n, (1n << 128n) - 1n, true), null, "MaxTokenOverflow");
});

// --- Static and Lean checks ----------------------------------------------------

test("CLMM theorem list matches the public Lean theorems per module, and AMM lists merge both families", () => {
  for (const mod of CLMM_MODULES) {
    assert.deepEqual(
      CLMM_THEOREMS.filter((t) => t.qualifiedName === `AmmMath.${mod}.${t.name}`).map((t) => t.name),
      publicTheorems(`AmmMath/${mod}.lean`),
      mod,
    );
  }
  assert.equal(AMM_THEOREMS.length, ALL_MODULES.reduce((n, m) => n + publicTheorems(`AmmMath/${m}.lean`).length, 0));
  const root = fs.readFileSync(path.join(PKG_ROOT, "AmmMath.lean"), "utf8");
  for (const mod of ALL_MODULES) assert.match(root, new RegExp(`^import AmmMath\\.${mod}$`, "m"));
});

test("tick constants in TickMath.lean match the JS port", async () => {
  const src = fs.readFileSync(path.join(PKG_ROOT, "AmmMath/TickMath.lean"), "utf8");
  const { TICK_BIT0_FACTOR, TICK_FACTORS } = await import("../src/clmm.mjs");
  const hex = [...src.matchAll(/0x[0-9a-f]+/g)].map((m) => BigInt(m[0]));
  assert.deepEqual(hex, [TICK_BIT0_FACTOR, ...TICK_FACTORS]);
  assert.match(src, /MIN_SQRT_PRICE_X64 : Nat := 4295048016\n/);
  assert.match(src, /MAX_SQRT_PRICE_X64 : Nat := 79226673521066979257578248091\n/);
});

test("#print axioms over every AmmMath module shows only propext, Quot.sound, Classical.choice", () => {
  lakeBuild();
  axiomAudit("AmmMath", ALL_MODULES.flatMap((m) => publicTheorems(`AmmMath/${m}.lean`).map((n) => `AmmMath.${m}.${n}`)));
});

for (const m of CLMM_MUTATIONS) {
  test(`mutation ${m.id}: reverted fixture compiles, mutation fails inside ${m.rejectedTheorem}`, () => {
    lakeBuild();
    assert.ok(publicTheorems(m.module).includes(m.rejectedTheorem));
    checkMutation(m);
  });
}

test("every mutations/*.lean file is listed", () => {
  const files = fs.readdirSync(path.join(PKG_ROOT, "mutations")).filter((f) => f.endsWith(".lean")).sort();
  assert.deepEqual(AMM_MUTATIONS.map((m) => path.basename(m.file)).sort(), files);
});
