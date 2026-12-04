// Spec families with a shipped proof script. Every entry reached the bar: reference and perturbed correct
// variants proven, buggy variants rejected with the broken clause as the goal.
// Each entry: the Rust function `prove` checks by default, the ProveLib module and statement macro,
// and the spec definition the function must refine. See docs/PROVE-GUIDE.md for the Rust shapes.

export const SPECS = {
  'token-vault.withdraw': {
    fn: 'token_vault::withdraw', lib: 'ProveLib.TokenVault', macro: 'refines_token_vault_withdraw',
    spec: 'VaultSpecs.TokenVault.withdraw',
  },
  'token-vault.deposit': {
    fn: 'token_vault::deposit', lib: 'ProveLib.TokenVault', macro: 'refines_token_vault_deposit',
    spec: 'VaultSpecs.TokenVault.deposit',
  },
  'fee-split.split': {
    fn: 'fee_splitter::split', lib: 'ProveLib.FeeSplitter', macro: 'refines_fee_split',
    spec: 'VaultSpecs.FeeSplitter.split', unfold: ['VaultSpecs.FeeSplitter.BPS_DENOM'], enc: false, tactic: 'prove_fee_split',
  },
  'escrow.settle': {
    fn: 'escrow::settle', lib: 'ProveLib.Escrow', macro: 'refines_escrow_settle',
    spec: 'VaultSpecs.Escrow.settle',
  },
  'escrow.cancel': {
    fn: 'escrow::cancel', lib: 'ProveLib.Escrow', macro: 'refines_escrow_cancel',
    spec: 'VaultSpecs.Escrow.cancel',
  },
  'timelock.claim': {
    fn: 'timelock_vault::claim', lib: 'ProveLib.TimeLock', macro: 'refines_timelock_claim',
    spec: 'VaultSpecs.TimeLockVault.claim', tactic: 'prove_timelock_claim',
  },
  'share-math.deposit': {
    fn: 'deposit', lib: 'ProveLib.ShareMath', macro: 'refines_share_math_deposit',
    spec: 'ShareMath.deposit', unfold: ['ShareMath.previewDeposit', 'ShareMath.mulDivFloor', 'ShareMath.mulDivFloorChecked', 'Nat.div_eq_zero_iff', 'ite_eq_right_iff'], enc: false, tactic: 'prove_share_math',
  },
  'share-math.redeem': {
    fn: 'redeem', lib: 'ProveLib.ShareMath', macro: 'refines_share_math_redeem',
    spec: 'ShareMath.redeem', unfold: ['ShareMath.previewRedeem', 'ShareMath.mulDivFloor', 'ShareMath.mulDivFloorChecked', 'Nat.div_eq_zero_iff', 'ite_eq_right_iff'], enc: false, tactic: 'prove_share_math',
  },
  // amm-cp: Raydium CP-Swap's curve helpers (u128 arguments). Only Raydium-shaped signatures fit.
  // `domain` is the theorem's precondition in words; it goes into the receipt with the result.
  'amm-cp.trading-fee': {
    fn: 'curve::fees::Fees::trading_fee', lib: 'ProveLib.AmmConstantProduct', macro: 'refines_amm_cp_trading_fee',
    spec: 'AmmMath.ConstantProduct.tradeFee', unfold: ['AmmMath.ConstantProduct.tradeFee', 'AmmMath.ConstantProduct.ceilDiv', 'AmmMath.ConstantProduct.FEE_DENOM'],
    enc: false, tactic: 'prove_amm_cp',
    domain: 'Some exactly when amount * rate + 1000000 <= u128::MAX, None otherwise; never panics',
  },
  'amm-cp.swap-base-input': {
    fn: 'curve::constant_product::ConstantProductCurve::swap_base_input_without_fees', lib: 'ProveLib.AmmConstantProduct',
    macro: 'refines_amm_cp_swap_base_input', spec: 'AmmMath.ConstantProduct.swapOut',
    unfold: ['AmmMath.ConstantProduct.swapOut', 'AmmMath.ConstantProduct.amountInLessFee', 'AmmMath.ConstantProduct.tradeFee', 'AmmMath.ConstantProduct.ceilDiv', 'AmmMath.ConstantProduct.FEE_DENOM'],
    enc: false, tactic: 'prove_amm_cp',
    domain: 'for inputs with input * output_vault <= u128::MAX, input_vault + input <= u128::MAX and input_vault + input > 0; outside this domain the function is not covered by this proof',
  },
  'amm-cp.lp-to-tokens': {
    fn: 'curve::constant_product::ConstantProductCurve::lp_tokens_to_trading_tokens', lib: 'ProveLib.AmmConstantProduct',
    macro: 'refines_amm_cp_lp_to_tokens', spec: 'AmmMath.ConstantProduct.lpToTokensFloor',
    unfold: ['AmmMath.ConstantProduct.lpToTokensFloor', 'AmmMath.ConstantProduct.lpToTokensCeil'], enc: false, tactic: 'prove_amm_cp',
    domain: 'and lpToTokensCeil for Ceiling; Some exactly when lp * vault <= u128::MAX for both vaults and supply > 0, None otherwise; never panics',
  },
};

// Family slugs expand to every operation in the family.
export const FAMILIES = {
  'token-vault': ['token-vault.withdraw', 'token-vault.deposit'],
  'vault-specs': ['token-vault.withdraw', 'token-vault.deposit', 'fee-split.split', 'escrow.settle', 'escrow.cancel', 'timelock.claim'],
  'escrow': ['escrow.settle', 'escrow.cancel'],
  'timelock': ['timelock.claim'],
  'fee-split': ['fee-split.split'],
  'share-math': ['share-math.deposit', 'share-math.redeem'],
  'amm-cp': ['amm-cp.trading-fee', 'amm-cp.swap-base-input', 'amm-cp.lp-to-tokens'],
};

/**
 * Parse `--spec` into obligations. Accepts comma-separated slugs, family slugs, and
 * `slug=module::function` to check a function other than the default.
 * @returns {{ slug: string, function: string }[]}
 */
export function parseSpecArg(arg) {
  if (!arg || !arg.trim()) throw new Error('--spec is required, for example --spec token-vault.withdraw');
  const out = [];
  for (const raw of arg.split(',').map((s) => s.trim()).filter(Boolean)) {
    const [slug, fn] = raw.split('=');
    const slugs = FAMILIES[slug] ?? [slug];
    if (fn && slugs.length !== 1) throw new Error(`"${slug}" is a family; give one operation with =function`);
    for (const s of slugs) {
      if (!SPECS[s]) throw new Error(`unknown spec "${s}". Offered: ${Object.keys(SPECS).join(', ')}`);
      const func = fn ?? SPECS[s].fn;
      if (!/^[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*$/.test(func)) throw new Error(`bad function path "${func}"`);
      out.push({ slug: s, function: func });
    }
  }
  return out;
}
