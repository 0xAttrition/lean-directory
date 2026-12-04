import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";


import {
  FEE_DENOM,
  U64_LIMIT,
  CONSTANT_PRODUCT_THEOREMS,
  CONSTANT_PRODUCT_MUTATIONS,
  amountInLessFee,
  deposit,
  lpToTokensCeil,
  lpToTokensFloor,
  swapInBeforeFee,
  swapInExactOut,
  swapOut,
  swapOutChecked,
  tradeFee,
  uint,
  withdraw,
} from "../src/constant-product.mjs";

import {
  PKG_ROOT,
  axiomAudit,
  checkMutation,
  lakeBuild,
  publicTheorems,
  validateSchema,
} from "./lean-harness.mjs";

const REPO_ROOT = path.resolve(PKG_ROOT, "..", "..");
const MODULE = "AmmMath/ConstantProduct.lean";

// Deterministic xorshift so failures reproduce.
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

// --- Reference vectors ------------------------------------------------------

test("swap rounding vectors from Raydium CP-Swap constant_product.rs::constant_product_swap_rounding", () => {
  // Source: raydium-cp-swap@3d69122790e97cd6aff24e8ba95940793773f58c, programs/cp-swap/src/curve/constant_product.rs.
  // Fee-free curve, so feeRate = 0. Tuples: (source_amount, swap_source, swap_destination, expected_out).
  const vectors = [
    [10n, 4_000_000n, 70_000_000_000n, 174_999n],
    [20n, 30_000n - 20n, 10_000n, 6n],
    [19n, 30_000n - 20n, 10_000n, 6n],
    [18n, 30_000n - 20n, 10_000n, 6n],
    [10n, 20_000n, 30_000n, 14n],
    [10n, 20_000n - 9n, 30_000n, 14n],
    [10n, 20_000n - 10n, 30_000n, 15n],
    [100n, 60_000n, 30_000n, 49n],
    [99n, 60_000n, 30_000n, 49n],
    [98n, 60_000n, 30_000n, 48n],
  ];
  for (const [dx, x, y, expected] of vectors) {
    const out = swapOut(x, y, dx, 0n);
    assert.equal(out, expected, `swapOut(${x}, ${y}, ${dx})`);
    assert.ok((x + dx) * (y - out) >= x * y, "reference test also asserts the invariant does not fall");
    assert.equal(swapOutChecked(x, y, dx, 0n), expected);
  }
});

test("LP ceiling vectors from Raydium CP-Swap constant_product.rs::trading_token_conversion", () => {
  // check_pool_token_rate(token_a, token_b, deposit, supply, expected_a, expected_b) with RoundDirection::Ceiling.
  const vectors = [
    [2n, 49n, 5n, 10n, 1n, 25n],
    [100n, 202n, 5n, 101n, 5n, 10n],
    [5n, 501n, 2n, 10n, 1n, 101n],
  ];
  for (const [a, b, lp, supply, ea, eb] of vectors) {
    assert.equal(lpToTokensCeil(lp, supply, a), ea);
    assert.equal(lpToTokensCeil(lp, supply, b), eb);
    assert.deepEqual(deposit({ x: a, y: b, supply }, lp)?.a0, ea);
  }
});

test("fee vectors computed by hand from the pinned fees.rs and calculator.rs formulas", () => {
  // The pinned source has no numeric test vectors with a non-zero fee; these were worked by hand:
  // fee = ceil(10_000 * 2_500 / 1e6) = 25; out = floor(9_975 * 1e6 / 1_009_975) = 9_876 (rem 486_900).
  assert.equal(tradeFee(10_000n, 2_500n), 25n);
  assert.equal(swapOut(1_000_000n, 1_000_000n, 10_000n, 2_500n), 9_876n);
  // Exact-out for the same 9_876: curve input ceil(9_876e6 / 990_124) = 9_975, gross-up ceil(9_975e6 / 997_500) = 10_000.
  assert.equal(swapInBeforeFee(1_000_000n, 1_000_000n, 9_876n), 9_975n);
  assert.equal(swapInExactOut(1_000_000n, 1_000_000n, 9_876n, 2_500n), 10_000n);
  // Dust: a 1-unit input pays a 1-unit fee (ceil(2_500 / 1e6) = 1) and receives nothing.
  assert.equal(tradeFee(1n, 2_500n), 1n);
  assert.equal(swapOut(1_000n, 1_000n, 1n, 2_500n), 0n);
});

// --- Mirror of every public theorem on sampled u64 inputs --------------------

test("JS mirror satisfies every ConstantProduct theorem on 3000 sampled u64 cases", () => {
  const r = rng(0x5eed1234);
  for (let i = 0; i < 3000; i++) {
    const bits = [8, 20, 40, 63][i % 4];
    const x = r(bits) | 1n, y = r(bits) | 1n, a = r(bits);
    const fee = r(20) % (FEE_DENOM + 1n);
    const n = amountInLessFee(a, fee);
    const o = swapOut(x, y, a, fee);
    assert.ok(o < y, "swap_out_lt_reserve");
    assert.ok(a * fee <= tradeFee(a, fee) * FEE_DENOM && o * (x + n) <= n * y, "swap_out_rounds_down");
    assert.ok(x * y <= (x + n) * (y - o), "swap_k_nondecreasing");
    if (y - o + amountInLessFee(o, fee) > 0n) {
      // Raydium keeps the LP fee in the pool: reserve x + amountIn when the other fee rates are 0.
      assert.ok(swapOut(y - o, x + a, o, fee) <= a, "swap_roundtrip_no_free_value");
    }
    assert.equal(swapOutChecked(x, y, a, fee), swapOut(x, y, a, fee), "swap_out_checked_total");

    const dy = r(bits) % y;
    if (fee < FEE_DENOM) {
      const s = swapInBeforeFee(x, y, dy);
      const total = swapInExactOut(x, y, dy, fee);
      assert.ok(x * dy <= s * (y - dy) && s * FEE_DENOM <= total * (FEE_DENOM - fee), "swap_exact_out_input_rounds_up");
      assert.ok(x * y <= (x + s) * (y - dy), "swap_exact_out_k_nondecreasing");
      if (total < U64_LIMIT) assert.ok(dy <= swapOut(x, y, total, fee), "swap_exact_out_covers_target");
    }

    const pool = { x, y, supply: r(bits) | 1n };
    const lp = r(bits) % (pool.supply * 2n) + 1n;
    const d = deposit(pool, lp);
    if (d) {
      assert.ok(lp * pool.x <= d.a0 * pool.supply && lp * pool.y <= d.a1 * pool.supply, "lp_deposit_rounds_up");
      assert.ok(pool.x * d.pool.supply <= d.pool.x * pool.supply && pool.y * d.pool.supply <= d.pool.y * pool.supply,
        "lp_deposit_share_value_nondecreasing");
      const w = withdraw(d.pool, lp);
      if (w) assert.ok(w.a0 <= d.a0 && w.a1 <= d.a1, "lp_deposit_then_withdraw_no_profit");
    }
    const w = withdraw(pool, lp);
    if (w) {
      assert.ok(w.a0 * pool.supply <= lp * pool.x && w.a1 * pool.supply <= lp * pool.y, "lp_withdraw_rounds_down");
      assert.ok(pool.x * w.pool.supply <= w.pool.x * pool.supply && pool.y * w.pool.supply <= w.pool.y * pool.supply,
        "lp_withdraw_share_value_nondecreasing");
    }
  }
});

test("swapOutChecked boundaries: u64 max succeeds, out-of-range inputs and fees above 100% return null", () => {
  const max = U64_LIMIT - 1n;
  assert.equal(swapOutChecked(max, max, max, 0n), swapOut(max, max, max, 0n));
  assert.equal(swapOutChecked(max, max, max, FEE_DENOM), 0n);
  assert.equal(swapOutChecked(U64_LIMIT, 1n, 1n, 0n), null);
  assert.equal(swapOutChecked(1n, U64_LIMIT, 1n, 0n), null);
  assert.equal(swapOutChecked(1n, 1n, U64_LIMIT, 0n), null);
  assert.equal(swapOutChecked(1n, 1n, 10n, 2n * FEE_DENOM), null, "fee above the input underflows checked_sub");
  assert.equal(swapOutChecked(0n, 1n, 0n, 0n), null, "empty input vault and zero input divide by zero");
});

test("deposit and withdraw reject what Raydium rejects", () => {
  assert.equal(deposit({ x: 10n, y: 10n, supply: 10n }, 0n), null);
  assert.equal(deposit({ x: 10n, y: 10n, supply: 0n }, 1n), null);
  assert.equal(deposit({ x: 1n, y: 100n, supply: 10n }, 1n), null, "token 0 amount floors to 0 and is not bumped");
  assert.equal(withdraw({ x: 10n, y: 10n, supply: 10n }, 11n), null);
  assert.equal(withdraw({ x: 1n, y: 100n, supply: 10n }, 1n), null);
});

// --- Input domain --------------------------------------------------------------

test("exported functions reject values outside the proven unsigned domain", () => {
  const bad = [-1n, 1.5, 10, "10", null, undefined, U64_LIMIT];
  for (const v of bad) {
    assert.throws(() => swapOut(v, 100n, 2n, 0n), /BigInt|must be in/, `swapOut x=${String(v)}`);
    assert.throws(() => swapOut(10n, v, 2n, 0n));
    assert.throws(() => swapOut(10n, 100n, v, 0n));
    assert.throws(() => swapInExactOut(10n, 100n, v, 0n));
    assert.throws(() => lpToTokensFloor(v, 10n, 10n));
    assert.throws(() => lpToTokensCeil(1n, v, 10n));
    assert.throws(() => deposit({ x: v, y: 10n, supply: 10n }, 1n));
    assert.throws(() => withdraw({ x: 10n, y: 10n, supply: 10n }, v));
  }
  // Fee rate must be in [0, FEE_DENOM]; exact-out also needs it below FEE_DENOM.
  assert.throws(() => swapOut(10n, 10n, 1n, FEE_DENOM + 1n), RangeError);
  assert.throws(() => swapOut(10n, 10n, 1n, -1n), RangeError);
  assert.throws(() => swapInExactOut(10n, 10n, 1n, FEE_DENOM), RangeError);
  assert.throws(() => lpToTokensFloor(1n, 0n, 10n), RangeError);
  assert.throws(() => swapInBeforeFee(10n, 10n, 10n), RangeError);
  assert.throws(() => deposit(null, 1n), TypeError);
  // The checked mirror throws on non-BigInt or negative input (Astra's regressions) and returns null past u64.
  assert.throws(() => swapOutChecked(-1n, 100n, 2n, 0n), RangeError);
  assert.throws(() => swapOutChecked(10n, -100n, 2n, 0n), RangeError);
  assert.throws(() => swapOutChecked(10n, 100n, 2, 0n), TypeError);
  assert.equal(uint("v", 0n), 0n);
});

// --- Static and Lean checks ----------------------------------------------------

test("theorem list in the JS mirror matches the public Lean theorems exactly", () => {
  assert.deepEqual(CONSTANT_PRODUCT_THEOREMS.map((t) => t.name), publicTheorems(MODULE));
});

test("zero sorry, admit, custom axiom or native_decide in AmmMath/", () => {
  const files = ["AmmMath.lean", ...fs.readdirSync(path.join(PKG_ROOT, "AmmMath")).map((f) => `AmmMath/${f}`)];
  for (const rel of files) {
    const src = fs.readFileSync(path.join(PKG_ROOT, rel), "utf8");
    assert.equal(/\bsorry\b/.test(src), false, `sorry in ${rel}`);
    assert.equal(/\badmit\b/.test(src), false, `admit in ${rel}`);
    assert.equal(/^\s*axiom\b/m.test(src), false, `axiom in ${rel}`);
    assert.equal(/native_decide/.test(src), false, `native_decide in ${rel}`);
  }
});

test("lake build succeeds and #print axioms shows only propext, Quot.sound, Classical.choice", () => {
  lakeBuild();
  axiomAudit("AmmMath", publicTheorems(MODULE).map((n) => `AmmMath.ConstantProduct.${n}`));
});

for (const m of CONSTANT_PRODUCT_MUTATIONS) {
  test(`mutation ${m.id}: reverted fixture compiles, mutation fails inside ${m.rejectedTheorem}`, () => {
    lakeBuild();
    assert.ok(publicTheorems(MODULE).includes(m.rejectedTheorem));
    checkMutation(m);
  });
}

test("registry manifest validates against registry/tool.schema.json and matches this package", () => {
  const schema = JSON.parse(fs.readFileSync(path.join(REPO_ROOT, "registry", "tool.schema.json"), "utf8"));
  const manifest = JSON.parse(fs.readFileSync(path.join(REPO_ROOT, "registry", "manifests", "amm-math.json"), "utf8"));
  assert.deepEqual(validateSchema(manifest, schema), []);
  // The validator itself catches an over-long summary.
  assert.notDeepEqual(validateSchema({ ...manifest, summary: "x".repeat(241) }, schema), []);
  const pkg = JSON.parse(fs.readFileSync(path.join(PKG_ROOT, "package.json"), "utf8"));
  assert.equal(manifest.packageName, pkg.name);
  assert.equal(manifest.tier, "core");
  assert.equal(manifest.category, "defi");
  assert.equal(manifest.lean.rootModule, "AmmMath");
  assert.equal(manifest.lean.toolchain, fs.readFileSync(path.join(PKG_ROOT, "lean-toolchain"), "utf8").trim());
  assert.equal(manifest.repository.path, "packages/amm-math");
});
