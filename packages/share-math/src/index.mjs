/**
 * @leansvm/share-math
 * BigInt mirror of the ShareMath Lean 4 definitions, plus theorem and mutation catalogs.
 * Zero runtime dependencies; runs in Node and Cloudflare Workers.
 * The mirror is tested against values computed by Lean (`#eval`), not kernel-proven.
 */

export const LEAN_TOOLCHAIN = "leanprover/lean4:v4.36.0";

const U64 = 1n << 64n;
const U128 = 1n << 128n;

/** Inputs must be non-negative BigInts: the Lean model is over Nat and rust-core over unsigned integers. */
function nat(x, name) {
  if (typeof x !== "bigint") throw new TypeError(`${name} must be a BigInt, got ${typeof x}`);
  if (x < 0n) throw new RangeError(`${name} must be non-negative, got ${x}`);
  return x;
}

function checkVault(v) {
  if (v === null || typeof v !== "object") throw new TypeError("vault must be an object");
  for (const k of ["totalAssets", "totalShares", "vAssets", "vShares"]) nat(v[k], `vault.${k}`);
  return v;
}

const nat3 = (a, b, d) => (nat(a, "a"), nat(b, "b"), nat(d, "d"));

/** floor(a * b / d); 0 when d = 0 (Lean Nat convention). */
export const mulDivFloor = (a, b, d) => (nat3(a, b, d), d === 0n ? 0n : (a * b) / d);

/** ceil(a * b / d) computed as (a * b + (d - 1)) / d; 0 when d = 0. */
export const mulDivCeil = (a, b, d) => (nat3(a, b, d), d === 0n ? 0n : (a * b + (d - 1n)) / d);

/** Checked floor matching rust-core: null on zero divisor, u128 overflow, or a result above u64. */
export function mulDivFloorChecked(a, b, d) {
  nat3(a, b, d);
  if (d === 0n || a * b >= U128) return null;
  const q = (a * b) / d;
  return q < U64 ? q : null;
}

/** Checked ceiling matching rust-core: null on zero divisor, u128 overflow of a*b + (d-1), or a result above u64. */
export function mulDivCeilChecked(a, b, d) {
  nat3(a, b, d);
  if (d === 0n || a * b + (d - 1n) >= U128) return null;
  const q = (a * b + (d - 1n)) / d;
  return q < U64 ? q : null;
}

const va = (v) => checkVault(v).totalAssets + v.vAssets;
const vs = (v) => checkVault(v).totalShares + v.vShares;

export const previewDeposit = (v, assets) => mulDivFloor(nat(assets, "assets"), vs(v), va(v));
export const previewMint = (v, shares) => mulDivCeil(nat(shares, "shares"), va(v), vs(v));
export const previewWithdraw = (v, assets) => mulDivCeil(nat(assets, "assets"), vs(v), va(v));
export const previewRedeem = (v, shares) => mulDivFloor(nat(shares, "shares"), va(v), vs(v));

/** Returns { vault, shares } or null when the deposit would mint 0 shares. */
export function deposit(v, assets) {
  const shares = previewDeposit(v, assets);
  if (shares === 0n) return null;
  return { vault: { ...v, totalAssets: v.totalAssets + assets, totalShares: v.totalShares + shares }, shares };
}

/** Returns { vault, assets }. */
export function mint(v, shares) {
  const assets = previewMint(v, shares);
  return { vault: { ...v, totalAssets: v.totalAssets + assets, totalShares: v.totalShares + shares }, assets };
}

/** Returns { vault, shares } or null when assets exceed the vault or shares burned exceed supply. */
export function withdraw(v, assets) {
  const shares = previewWithdraw(v, assets);
  if (assets > v.totalAssets || shares > v.totalShares) return null;
  return { vault: { ...v, totalAssets: v.totalAssets - assets, totalShares: v.totalShares - shares }, shares };
}

/** Returns { vault, assets } or null when shares exceed supply or the payout exceeds vault assets. */
export function redeem(v, shares) {
  const assets = previewRedeem(v, shares);
  if (shares > v.totalShares || assets > v.totalAssets) return null;
  return { vault: { ...v, totalAssets: v.totalAssets - assets, totalShares: v.totalShares - shares }, assets };
}

export const donate = (v, assets) => ({ ...checkVault(v), totalAssets: v.totalAssets + nat(assets, "assets") });

export const emptyVault = (vAssets, vShares) =>
  ({ totalAssets: 0n, totalShares: 0n, vAssets: nat(vAssets, "vAssets"), vShares: nat(vShares, "vShares") });

/** Lean `applyOp`: op = { kind: "deposit"|"mint"|"withdraw"|"redeem"|"donate", amount }. Rejected ops are no-ops. */
export function applyOp(v, op) {
  if (op.kind === "donate") return donate(v, op.amount);
  const fn = { deposit, mint, withdraw, redeem }[op.kind];
  if (!fn) throw new Error(`unknown op ${op.kind}`);
  return fn(v, op.amount)?.vault ?? v;
}

export const runOps = (v, ops) => ops.reduce(applyOp, checkVault(v));

const t = (module, name, summary) => Object.freeze({ module, name, qualifiedName: `ShareMath.${name}`, summary });

export const SHARE_MATH_THEOREMS = Object.freeze([
  t("MulDiv", "mulDivFloorChecked_sound", "Checked floor returns a value only with a nonzero divisor and a u128 product; the value is the exact floor and fits u64."),
  t("MulDiv", "mulDivCeilChecked_sound", "Checked ceiling returns a value only when a*b + (d-1) fits u128 and d > 0; the value is the exact ceiling and fits u64."),
  t("Conversion", "deposit_then_redeem_no_profit", "Depositing then redeeming the minted shares returns at most the deposit."),
  t("Conversion", "mint_ceil_ge_deposit_assets", "Assets charged for a mint would deposit back into at least the minted shares."),
  t("Conversion", "withdraw_burns_at_least_redeem_shares", "Shares burned by a withdraw redeem for at least the assets withdrawn."),
  t("Conversion", "zero_share_deposit_rejected", "A deposit that would mint 0 shares is rejected."),
  t("Conversion", "deposit_share_price_nondecreasing", "Deposit never lowers (totalAssets + vAssets) / (totalShares + vShares)."),
  t("Conversion", "mint_share_price_nondecreasing", "Mint never lowers the share price."),
  t("Conversion", "withdraw_share_price_nondecreasing", "Withdraw never lowers the share price."),
  t("Conversion", "redeem_share_price_nondecreasing", "Redeem never lowers the share price."),
  t("Conversion", "deposit_loss_lt_one_share", "A depositor's rounding loss is below the price of one share."),
  t("Traces", "trace_preserves_share_price", "Over any sequence of deposits, mints, withdrawals, redemptions and donations the share price never falls."),
  t("Traces", "trace_preserves_ratio_invariant", "Every state reachable from an empty vault satisfies totalShares * vAssets <= totalAssets * vShares."),
  t("Traces", "redeem_le_total_assets_reachable", "In any reachable state, redeeming at most the supply quotes a payout no larger than the vault's assets."),
  t("Inflation", "first_depositor_attack_no_profit", "With offsets (1, offset >= 1), attacker deposit, donation, one victim deposit and full redemption never pays the attacker more than it put in."),
  t("Inflation", "multi_victim_zero_share_rejected_no_profit", "Any number of victim deposits that would mint 0 shares are rejected and leave the vault unchanged."),
  t("Inflation", "zero_offset_inflation_attack_witness", "In an externally bootstrapped classic vault (no offsets, assumed start state (1, 1)), donate 3 and victim 7 let the attacker redeem 5 for 4."),
]);

/**
 * Each mutation file differs from a compiling baseline only between `-- MUTATION BEGIN` and `-- MUTATION END`.
 * `safeBlock` is the baseline text for that region; `brokenTheorems` are the declarations in the file
 * where the kernel must report the rejection.
 */
const m = (id, brokenTheorem, brokenTheorems, safeBlock, plainEnglish) =>
  Object.freeze({ id, mutationFile: `mutations/${id}.lean`, brokenTheorem, brokenTheorems: Object.freeze(brokenTheorems), safeBlock, plainEnglish });

export const SHARE_MATH_MUTATIONS = Object.freeze([
  m("deposit_rounds_up", "ShareMath.deposit_then_redeem_no_profit", ["deposit_then_redeem_no_profit"],
    `def previewDeposit (assets totalAssets totalShares vAssets vShares : Nat) : Nat :=
  assets * (totalShares + vShares) / (totalAssets + vAssets)`,
    "previewDeposit rounds shares up; deposit 1 into (10, 1) mints 1 share worth 4."),
  m("withdraw_rounds_down", "ShareMath.withdraw_share_price_nondecreasing", ["withdraw_share_price_nondecreasing"],
    `def previewWithdraw (assets totalAssets totalShares vAssets vShares : Nat) : Nat :=
  (assets * (totalShares + vShares) + (totalAssets + vAssets - 1)) / (totalAssets + vAssets)`,
    "previewWithdraw rounds shares burned down; withdrawing 5 from (10, 1) burns 0 shares."),
  m("redeem_rounds_up", "ShareMath.redeem_share_price_nondecreasing", ["redeem_share_price_nondecreasing"],
    `def previewRedeem (shares totalAssets totalShares vAssets vShares : Nat) : Nat :=
  shares * (totalAssets + vAssets) / (totalShares + vShares)`,
    "previewRedeem rounds the payout up, lowering the price for remaining holders."),
  m("zero_offset_inflation", "ShareMath.first_depositor_attack_no_profit", ["first_depositor_attack_no_profit"],
    `def vA : Nat := 1
def vS : Nat := 1`,
    "Virtual offsets set to 0 (classic bootstrapped vault); deposit 1, donate 3, victim 7 lets the attacker redeem 5."),
  m("allow_zero_share_deposit", "ShareMath.zero_share_deposit_rejected", ["zero_share_deposit_rejected", "astra_sequence_no_profit"],
    `def deposit (v : Vault) (assets : Nat) : Option (Vault × Nat) :=
  let shares := previewDeposit assets v.totalAssets v.totalShares v.vAssets v.vShares
  if shares = 0 then none
  else some ({ v with totalAssets := v.totalAssets + assets,
                      totalShares := v.totalShares + shares }, shares)`,
    "Zero-share check removed; Astra's six 1-asset victims are absorbed and the attacker redeems 5 for 4."),
]);
