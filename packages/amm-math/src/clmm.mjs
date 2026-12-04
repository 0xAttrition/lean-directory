/**
 * @leansvm/amm-math CLMM mirror: BigInt port of the Raydium CLMM maths that
 * AmmMath.SqrtPrice, AmmMath.ClmmStep and AmmMath.TickMath model.
 * Pinned to raydium-io/raydium-clmm@6d7a0f82d2f293c553c69aaf943377367c6c4cc6,
 * programs/amm/src/libraries/{tick_math,sqrt_price_math,liquidity_math,full_math}.rs.
 */
import { uint } from "./constant-product.mjs";

export const CLMM_REFERENCE = Object.freeze({
  program: "Raydium CLMM",
  repo: "https://github.com/raydium-io/raydium-clmm",
  commit: "6d7a0f82d2f293c553c69aaf943377367c6c4cc6",
  files: Object.freeze([
    "programs/amm/src/libraries/tick_math.rs",
    "programs/amm/src/libraries/sqrt_price_math.rs",
    "programs/amm/src/libraries/liquidity_math.rs",
    "programs/amm/src/libraries/full_math.rs",
  ]),
});

// tick_math.rs constants, verbatim.
export const MIN_TICK = -443636;
export const MAX_TICK = 443636;
export const MIN_SQRT_PRICE_X64 = 4295048016n;
export const MAX_SQRT_PRICE_X64 = 79226673521066979257578248091n;
export const Q64 = 1n << 64n;
const U64_MAX = (1n << 64n) - 1n;
const U128_LIMIT = 1n << 128n;
const U128_MAX = U128_LIMIT - 1n;

/** tick_math.rs magic factors for bits 1..18 (bit 0 seeds the ratio), verbatim. */
export const TICK_BIT0_FACTOR = 0xfffcb933bd6fb800n;
export const TICK_FACTORS = Object.freeze([
  0xfff97272373d4000n, 0xfff2e50f5f657000n, 0xffe5caca7e10f000n, 0xffcb9843d60f7000n,
  0xff973b41fa98e800n, 0xff2ea16466c9b000n, 0xfe5dee046a9a3800n, 0xfcbe86c7900bb000n,
  0xf987a7253ac65800n, 0xf3392b0822bb6000n, 0xe7159475a2caf000n, 0xd097f3bdfd2f2000n,
  0xa9f746462d9f8000n, 0x70d869a156f31c00n, 0x31be135f97ed3200n, 0x9aa508b5b85a500n,
  0x5d6af8dedc582cn, 0x2216e584f5fan,
]);

function tickIn(tick) {
  if (!Number.isInteger(tick)) throw new TypeError("tick must be an integer Number");
  if (tick < MIN_TICK || tick > MAX_TICK) throw new RangeError("tick out of range");
  return tick;
}

/** get_sqrt_price_at_tick. */
export function sqrtPriceAtTick(tick) {
  tickIn(tick);
  const abs = BigInt(Math.abs(tick));
  let ratio = abs & 1n ? TICK_BIT0_FACTOR : Q64;
  TICK_FACTORS.forEach((c, i) => {
    if (abs & (1n << BigInt(i + 1))) ratio = (ratio * c) >> 64n;
  });
  return tick > 0 ? U128_MAX / ratio : ratio;
}

/** get_tick_at_sqrt_price, ported with i128 semantics (BigInt >> is arithmetic like Rust's i128 >>). */
export function tickAtSqrtPrice(sqrtPriceX64) {
  uint("sqrtPriceX64", sqrtPriceX64, U128_LIMIT);
  if (sqrtPriceX64 < MIN_SQRT_PRICE_X64 || sqrtPriceX64 >= MAX_SQRT_PRICE_X64) throw new RangeError("sqrt price out of range");
  const msb = BigInt(sqrtPriceX64.toString(2).length - 1);
  const log2pIntegerX32 = (msb - 64n) << 32n;
  let bit = 0x8000_0000_0000_0000n;
  let log2pFractionX64 = 0n;
  let r = msb >= 64n ? sqrtPriceX64 >> (msb - 63n) : sqrtPriceX64 << (63n - msb);
  for (let precision = 0; bit > 0n && precision < 16; precision++) {
    r *= r;
    const more = r >> 127n;
    r >>= 63n + more;
    log2pFractionX64 += bit * more;
    bit >>= 1n;
  }
  const log2pX32 = log2pIntegerX32 + (log2pFractionX64 >> 32n);
  const logSqrt10001X64 = log2pX32 * 59543866431248n;
  const tickLow = Number((logSqrt10001X64 - 184467440737095516n) >> 64n);
  const tickHigh = Number((logSqrt10001X64 + 15793534762490258745n) >> 64n);
  if (tickLow === tickHigh) return tickLow;
  return sqrtPriceAtTick(tickHigh) <= sqrtPriceX64 ? tickHigh : tickLow;
}

const mulDivFloor = (a, b, d) => (a * b) / d;
const mulDivCeil = (a, b, d) => (a * b + d - 1n) / d;

function sorted(pa, pb) {
  uint("sqrtPriceA", pa, U128_LIMIT);
  uint("sqrtPriceB", pb, U128_LIMIT);
  return pa <= pb ? [pa, pb] : [pb, pa];
}

/** get_delta_amount_0_unsigned without the u64 cap: L * 2^64 * (hi - lo) / (lo * hi). */
export function amount0Delta(liquidity, pa, pb, roundUp) {
  uint("liquidity", liquidity, U128_LIMIT);
  const [lo, hi] = sorted(pa, pb);
  if (lo === 0n) throw new RangeError("zero sqrt price");
  return (roundUp ? mulDivCeil : mulDivFloor)(liquidity << 64n, hi - lo, lo * hi);
}

/** get_delta_amount_1_unsigned without the u64 cap: L * (hi - lo) / 2^64. */
export function amount1Delta(liquidity, pa, pb, roundUp) {
  uint("liquidity", liquidity, U128_LIMIT);
  const [lo, hi] = sorted(pa, pb);
  return (roundUp ? mulDivCeil : mulDivFloor)(liquidity, hi - lo, Q64);
}

/** get_delta_amount_{0,1}_unsigned with the program's checks: null on zero price or > u64::MAX. */
export function amount0DeltaChecked(liquidity, pa, pb, roundUp) {
  const [lo] = sorted(pa, pb);
  if (lo === 0n) return null;
  const r = amount0Delta(liquidity, pa, pb, roundUp);
  return r <= U64_MAX ? r : null;
}
export function amount1DeltaChecked(liquidity, pa, pb, roundUp) {
  const r = amount1Delta(liquidity, pa, pb, roundUp);
  return r <= U64_MAX ? r : null;
}

/** get_delta_amounts_for_swap without the u64 cap: input rounds up, output rounds down. */
export function deltaAmountsForSwap(pa, pb, liquidity, zeroForOne) {
  return zeroForOne
    ? { amountIn: amount0Delta(liquidity, pa, pb, true), amountOut: amount1Delta(liquidity, pa, pb, false) }
    : { amountIn: amount1Delta(liquidity, pa, pb, true), amountOut: amount0Delta(liquidity, pa, pb, false) };
}

/** get_next_sqrt_price_from_input (the U256 fast path; the fallback is unreachable for u64 amounts). */
export function nextSqrtPriceFromInput(sqrtPrice, liquidity, amountIn, zeroForOne) {
  uint("sqrtPrice", sqrtPrice, U128_LIMIT);
  uint("liquidity", liquidity, U128_LIMIT);
  uint("amountIn", amountIn);
  if (sqrtPrice < MIN_SQRT_PRICE_X64 || sqrtPrice >= MAX_SQRT_PRICE_X64) throw new RangeError("sqrt price out of range");
  if (liquidity === 0n) throw new RangeError("zero liquidity");
  if (amountIn === 0n) return sqrtPrice;
  if (zeroForOne) {
    const n1 = liquidity << 64n;
    return mulDivCeil(n1, sqrtPrice, n1 + amountIn * sqrtPrice);
  }
  const next = sqrtPrice + (amountIn << 64n) / liquidity;
  if (next >= U128_LIMIT) throw new RangeError("sqrt price overflow");
  return next;
}

const T = (mod, name, summary) => Object.freeze({ name, qualifiedName: `AmmMath.${mod}.${name}`, summary });

export const CLMM_THEOREMS = Object.freeze([
  T("SqrtPrice", "amount0_delta_checked_exact", "Checked token-0 delta returns exactly the spec when the lower price is non-zero and the result fits u64."),
  T("SqrtPrice", "amount1_delta_checked_exact", "Checked token-1 delta returns exactly the spec when the result fits u64."),
  T("SqrtPrice", "add_then_remove_liquidity_no_profit", "Adding liquidity charges the ceiling and removing pays the floor, for both tokens."),
  T("SqrtPrice", "split_range_payout_le_unsplit", "Splitting a range at an interior price never pays out more than the unsplit range."),
  T("ClmmStep", "swap_step_amount_in_rounds_up", "A swap step's input is at least the real-valued input between the two prices."),
  T("ClmmStep", "swap_step_amount_out_rounds_down", "A swap step's output is at most the real-valued output between the two prices."),
  T("ClmmStep", "swap_step_next_sqrt_price_favors_pool", "The next sqrt price rounds toward the current price in both directions."),
  T("ClmmStep", "swap_step_input_within_budget", "A step that stops short charges no more than the input it was given."),
  T("TickMath", "sqrt_price_at_extreme_ticks", "Raydium's anchor values at MIN_TICK, 0 and MAX_TICK."),
  T("TickMath", "sqrt_price_at_tick_well_defined", "For every tick the ratio is positive and at most 2^64, so the result fits u128 with no division by zero."),
  T("TickMath", "tick_factor_steps_monotone", "Each factor step is monotone and non-increasing (per step, not whole-function)."),
]);

export const CLMM_MUTATIONS = Object.freeze([
  Object.freeze({
    id: "clmm_step_rounds_wrong",
    file: "mutations/clmm_step_rounds_wrong.lean",
    module: "AmmMath/ClmmStep.lean",
    bug: "Zero-for-one swap step rounds the token-1 output up, paying the trader rounding dust on every step.",
    original: "     amount1Delta L pa pb false)",
    mutated: "     amount1Delta L pa pb true)",
    rejectedTheorem: "swap_step_amount_out_rounds_down",
    counterexample: "pa = 1, pb = 2, L = 1: output ceil(1 / 2^64) = 1, and 1 * 2^64 > 1 * 1.",
  }),
]);

/** Mutations of the JS port itself; the Rust-generated tick fixture must catch each one. */
export const CLMM_JS_MUTATIONS = Object.freeze([
  Object.freeze({
    id: "tick_bit0_factor_off_by_one",
    file: "src/clmm.mjs",
    bug: "Bit-0 tick factor off by one in its last digit; the exhaustive sweep and the anchors still pass.",
    // Built from the constant so the literal occurs once in this file.
    original: `TICK_BIT0_FACTOR = 0x${TICK_BIT0_FACTOR.toString(16)}n;`,
    mutated: `TICK_BIT0_FACTOR = 0x${(TICK_BIT0_FACTOR + 1n).toString(16)}n;`,
  }),
]);
