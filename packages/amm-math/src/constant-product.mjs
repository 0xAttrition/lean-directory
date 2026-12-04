/**
 * @leansvm/amm-math constant-product mirror.
 * BigInt mirror of AmmMath.ConstantProduct (Lean), pinned to Raydium CP-Swap
 * commit 3d69122790e97cd6aff24e8ba95940793773f58c. Zero dependencies.
 * Fee rates are in millionths (Raydium FEE_RATE_DENOMINATOR_VALUE): 2500n is 0.25%.
 */

export const LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0";
export const REFERENCE = Object.freeze({
  program: "Raydium CP-Swap",
  repo: "https://github.com/raydium-io/raydium-cp-swap",
  commit: "3d69122790e97cd6aff24e8ba95940793773f58c",
  files: Object.freeze([
    "programs/cp-swap/src/curve/constant_product.rs",
    "programs/cp-swap/src/curve/fees.rs",
    "programs/cp-swap/src/curve/calculator.rs",
    "programs/cp-swap/src/instructions/deposit.rs",
    "programs/cp-swap/src/instructions/withdraw.rs",
  ]),
});

export const FEE_DENOM = 1_000_000n;
export const U64_LIMIT = 1n << 64n;
export const U128_LIMIT = 1n << 128n;

/**
 * Input guard for every exported function: a BigInt in [0, limit). The Lean
 * model is over Nat and the program over unsigned integers, so negative,
 * fractional or non-BigInt values are outside the proven domain.
 */
export function uint(name, v, limit = U64_LIMIT) {
  if (typeof v !== "bigint") throw new TypeError(`${name} must be a BigInt`);
  if (v < 0n || v >= limit) throw new RangeError(`${name} must be in [0, ${limit})`);
  return v;
}
const feeRateIn = (v) => uint("feeRate", v, FEE_DENOM + 1n);

export function ceilDiv(n, d) {
  uint("n", n, U128_LIMIT);
  if (uint("d", d, U128_LIMIT) === 0n) throw new RangeError("d must be positive");
  return (n + d - 1n) / d;
}
export const tradeFee = (amountIn, feeRate) =>
  ceilDiv(uint("amountIn", amountIn) * feeRateIn(feeRate), FEE_DENOM);
export const amountInLessFee = (amountIn, feeRate) => amountIn - tradeFee(amountIn, feeRate);

/** Exact-in output. Lean `swapOut` divides by zero as 0; the program panics, so we throw. */
export function swapOut(x, y, amountIn, feeRate) {
  uint("x", x);
  uint("y", y);
  const n = amountInLessFee(amountIn, feeRate);
  if (x + n === 0n) throw new RangeError("empty input vault and zero input");
  return (n * y) / (x + n);
}

export function swapInBeforeFee(x, y, dy) {
  uint("x", x);
  uint("y", y);
  if (!(uint("dy", dy) < y)) throw new RangeError("dy must be below the output reserve");
  return ceilDiv(x * dy, y - dy);
}

/** Exact-out input including the fee gross-up. Requires dy < y and feeRate < FEE_DENOM. */
export function swapInExactOut(x, y, dy, feeRate) {
  if (!(feeRateIn(feeRate) < FEE_DENOM)) throw new RangeError("feeRate must be below FEE_DENOM");
  return ceilDiv(swapInBeforeFee(x, y, dy) * FEE_DENOM, FEE_DENOM - feeRate);
}

function lpArgs(lp, supply, vault) {
  uint("lp", lp);
  uint("vault", vault);
  if (uint("supply", supply) === 0n) throw new RangeError("supply must be positive");
}

export function lpToTokensFloor(lp, supply, vault) {
  lpArgs(lp, supply, vault);
  return (lp * vault) / supply;
}

export function lpToTokensCeil(lp, supply, vault) {
  lpArgs(lp, supply, vault);
  const q = (lp * vault) / supply;
  return (lp * vault) % supply !== 0n && q !== 0n ? q + 1n : q;
}

function poolIn(pool) {
  if (pool === null || typeof pool !== "object") throw new TypeError("pool must be an object");
  uint("pool.x", pool.x);
  uint("pool.y", pool.y);
  uint("pool.supply", pool.supply);
}
// The program's u64 token and supply arithmetic fails past u64; the Lean model is unbounded.
const fitsU64 = (p) => p.x < U64_LIMIT && p.y < U64_LIMIT && p.supply < U64_LIMIT;

/** Mint `lp` shares; returns null where Raydium rejects (ZeroTradingTokens or u64 overflow). */
export function deposit(pool, lp) {
  poolIn(pool);
  if (uint("lp", lp) === 0n || pool.supply === 0n) return null;
  const a0 = lpToTokensCeil(lp, pool.supply, pool.x);
  const a1 = lpToTokensCeil(lp, pool.supply, pool.y);
  if (a0 === 0n || a1 === 0n) return null;
  const next = { x: pool.x + a0, y: pool.y + a1, supply: pool.supply + lp };
  return fitsU64(next) ? { pool: next, a0, a1 } : null;
}

/** Burn `lp` shares; returns null where Raydium rejects. */
export function withdraw(pool, lp) {
  poolIn(pool);
  if (uint("lp", lp) === 0n || pool.supply < lp) return null;
  const a0 = lpToTokensFloor(lp, pool.supply, pool.x);
  const a1 = lpToTokensFloor(lp, pool.supply, pool.y);
  if (a0 === 0n || a1 === 0n) return null;
  return { pool: { x: pool.x - a0, y: pool.y - a1, supply: pool.supply - lp }, a0, a1 };
}

/**
 * Lean `swapOutChecked`: u64 inputs, checked u128 steps, u64 output. Values at
 * or above 2^64 and fee rates that underflow return null, as the program fails;
 * non-BigInt or negative values throw, since no program input can take them.
 */
export function swapOutChecked(x, y, amountIn, feeRate) {
  for (const [k, v] of Object.entries({ x, y, amountIn, feeRate })) uint(k, v, Infinity);
  if (!(x < U64_LIMIT && y < U64_LIMIT && amountIn < U64_LIMIT && feeRate < U64_LIMIT)) return null;
  const m = amountIn * feeRate;
  if (m >= U128_LIMIT || m + FEE_DENOM >= U128_LIMIT) return null;
  const fee = (m + FEE_DENOM - 1n) / FEE_DENOM;
  if (fee > amountIn) return null;
  const n = amountIn - fee;
  const num = n * y;
  const den = x + n;
  if (num >= U128_LIMIT || den >= U128_LIMIT || den === 0n) return null;
  const out = num / den;
  return out < U64_LIMIT ? out : null;
}

const T = (name, summary) => Object.freeze({ name, qualifiedName: `AmmMath.ConstantProduct.${name}`, summary });

export const CONSTANT_PRODUCT_THEOREMS = Object.freeze([
  T("swap_out_lt_reserve", "An exact-in swap never pays out the whole output reserve."),
  T("swap_out_rounds_down", "The trade fee rounds up and exact-in output rounds down, both in the pool's favour."),
  T("swap_k_nondecreasing", "k never decreases across an exact-in swap, on the fee-excluded vault amounts Raydium compares."),
  T("swap_roundtrip_no_free_value", "Swapping in and straight back never returns more than the original input."),
  T("swap_exact_out_input_rounds_up", "Exact-out input rounds up on the curve and again on the fee gross-up."),
  T("swap_exact_out_k_nondecreasing", "k never decreases across an exact-out swap."),
  T("swap_exact_out_covers_target", "Paying the exact-out quote as an exact-in swap returns at least the requested output."),
  T("lp_deposit_rounds_up", "A deposit charges at least the value of the LP shares it mints, in both tokens."),
  T("lp_withdraw_rounds_down", "A withdrawal pays at most the value of the LP shares it burns, in both tokens."),
  T("lp_deposit_share_value_nondecreasing", "Deposits never lower reserves per LP share."),
  T("lp_withdraw_share_value_nondecreasing", "Withdrawals never lower reserves per LP share."),
  T("lp_deposit_then_withdraw_no_profit", "Minting LP shares and burning them at once never returns more than was deposited."),
  T("swap_out_checked_sound", "If the checked u128 execution returns, it equals the spec and fits in u64."),
  T("swap_out_checked_total", "With u64 reserves and input and a fee rate up to 100%, no checked step overflows."),
]);

/**
 * Each mutation file is the production module with exactly one line changed
 * (`original` -> `mutated`) under a comment header. Reverting that line gives
 * back the production module byte for byte, which the tests compile first.
 */
export const CONSTANT_PRODUCT_MUTATIONS = Object.freeze([
  Object.freeze({
    id: "swap_rounds_up_out",
    file: "mutations/swap_rounds_up_out.lean",
    module: "AmmMath/ConstantProduct.lean",
    bug: "Exact-in output uses ceiling division, paying the trader the rounding dust.",
    original: "  amountInLessFee amountIn feeRate * y / (x + amountInLessFee amountIn feeRate)",
    mutated: "  ceilDiv (amountInLessFee amountIn feeRate * y) (x + amountInLessFee amountIn feeRate)",
    rejectedTheorem: "swap_out_rounds_down",
    counterexample: "x = y = 10, amountIn = 1, feeRate = 0: output ceil(10 / 11) = 1, and 1 * 11 > 1 * 10.",
  }),
  Object.freeze({
    id: "lp_mint_rounds_up",
    file: "mutations/lp_mint_rounds_up.lean",
    module: "AmmMath/ConstantProduct.lean",
    bug: "Deposit charges the floor of the token-0 share value, so LP minted rounds up against existing holders.",
    original: "    let a0 := lpToTokensCeil lp p.supply p.x",
    mutated: "    let a0 := lpToTokensFloor lp p.supply p.x",
    rejectedTheorem: "lp_deposit_rounds_up",
    counterexample: "x = 2, y = 3, supply = 3, lp = 2: charge floor(4 / 3) = 1 of token 0, and 2 * 2 > 1 * 3.",
  }),
]);
