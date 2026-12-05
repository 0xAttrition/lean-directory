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

// stake-pool: SPL Stake Pool's `Fee::apply` and `StakePool::calc_*` helpers (state.rs at 26ca9dd). Every
// statement gives the exact Option result for all inputs, so none needs a domain. The field-parametrised
// macros take the `StakePool` field the wrapper reads as their first argument.
const SP = 'ShareMath.StakePool';
const spUnfold = (...defs) => [...defs, 'toU64', 'U64_MAX', 'U128_MAX'].map((d) => `${SP}.${d}`);
const spOp = (fn, macro, spec, unfold) => ({ fn: `state::${fn}`, lib: 'ProveLib.StakePool', macro, spec: `${SP}.${spec}`,
  unfold: spUnfold(...unfold), enc: false, tactic: 'prove_stake_pool', domain: 'all inputs; never panics' });
const feeDefs = ['feeApply'];
Object.assign(SPECS, {
  'stake-pool.fee-apply': spOp('Fee::apply', 'refines_stake_pool_fee_apply', 'feeApply', feeDefs),
  'stake-pool.deposit': spOp('StakePool::calc_pool_tokens_for_deposit', 'refines_stake_pool_deposit', 'poolTokensForDeposit', []),
  'stake-pool.withdraw': spOp('StakePool::calc_lamports_withdraw_amount', 'refines_stake_pool_withdraw', 'lamportsWithdrawAmount', []),
  'stake-pool.stake-referral-fee': spOp('StakePool::calc_pool_tokens_stake_referral_fee', 'refines_stake_pool_referral_fee stake_referral_fee', 'referralFee', []),
  'stake-pool.sol-referral-fee': spOp('StakePool::calc_pool_tokens_sol_referral_fee', 'refines_stake_pool_referral_fee sol_referral_fee', 'referralFee', []),
  'stake-pool.stake-deposit-fee': spOp('StakePool::calc_pool_tokens_stake_deposit_fee', 'refines_stake_pool_fee_wrapper stake_deposit_fee', 'poolTokensFee', feeDefs),
  'stake-pool.sol-deposit-fee': spOp('StakePool::calc_pool_tokens_sol_deposit_fee', 'refines_stake_pool_fee_wrapper sol_deposit_fee', 'poolTokensFee', feeDefs),
  'stake-pool.stake-withdrawal-fee': spOp('StakePool::calc_pool_tokens_stake_withdrawal_fee', 'refines_stake_pool_fee_wrapper stake_withdrawal_fee', 'poolTokensFee', feeDefs),
  'stake-pool.sol-withdrawal-fee': spOp('StakePool::calc_pool_tokens_sol_withdrawal_fee', 'refines_stake_pool_fee_wrapper sol_withdrawal_fee', 'poolTokensFee', feeDefs),
  'stake-pool.epoch-fee': spOp('StakePool::calc_epoch_fee_amount', 'refines_stake_pool_epoch_fee', 'epochFeeAmount', feeDefs),
  'stake-pool.lamports-per-token': spOp('StakePool::get_lamports_per_pool_token', 'refines_stake_pool_lamports_per_token', 'lamportsPerPoolToken', []),
});

// svm-transfer: a lamport transfer between two shim accounts (`&mut` structs with plain fields, not
// solana_program::AccountInfo) against SvmModel.Transfer.transferLamports. Fixture: test/fixtures/svm-transfer.
// `trusted` goes into receipt.trusted[] when the obligation is proven.
SPECS['svm-transfer.transfer-lamports'] = {
  fn: 'transfer_lamports', lib: 'ProveLib.SvmTransfer', macro: 'refines_svm_transfer_lamports',
  spec: 'SvmModel.Transfer.transferLamports', enc: false, tactic: 'prove_svm_transfer',
  domain: 'all inputs; never panics',
  trusted: 'svm-transfer proves Rust written against plain-field AccountInfo shim structs passed as &mut; the adapter from solana_program::AccountInfo (Rc<RefCell<...>> borrows) onto the shim is not proven',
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
  'stake-pool': Object.keys(SPECS).filter((s) => s.startsWith('stake-pool.')),
  'svm-transfer': ['svm-transfer.transfer-lamports'],
};

/** `author.<op>` -> the statement `CustomSpec.<op>_spec` it names (`-` becomes `_`); null for Lean Directory slugs. */
export const authorSpecDef = (slug) => (slug.startsWith('author.') ? `CustomSpec.${slug.slice(7).replace(/-/g, '_')}_spec` : null);

/** `no-panic`: the statement is generated by prove (the function returns, for every input), not taken from a spec. */
export const NO_PANIC = 'no-panic';

const RUST_PATH =/^[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*$/;

/**
 * Parse `--spec` into obligations. Accepts comma-separated slugs, family slugs, and
 * `slug=module::function` to check a function other than the default. With `--spec-file`, every item must
 * be `author.<op>=module::function` (a statement `CustomSpec.<op>_spec` in that file). Author and Lean
 * Directory specs never share a run: the author file is imported into Expected.lean, where it could
 * redefine names a Lean Directory statement uses.
 * @returns {{ slug: string, function: string }[]}
 */
export function parseSpecArg(arg, { hasSpecFile = false } = {}) {
  if (!arg || !arg.trim()) throw new Error('--spec is required, for example --spec token-vault.withdraw');
  const items = arg.split(',').map((s) => s.trim()).filter(Boolean);
  const authored = items.filter((s) => s.startsWith('author.')).length;
  if (authored && authored !== items.length) throw new Error('cannot mix author.* specs with Lean Directory specs in one run');
  if (authored && !hasSpecFile) throw new Error('--spec-file is required for author.* specs');
  if (!authored && hasSpecFile) throw new Error('--spec-file needs author.* specs, for example --spec author.debit=ledger::debit');
  const noPanic = items.filter((s) => s.split('=')[0] === NO_PANIC).length;
  if (noPanic && noPanic !== items.length) throw new Error('cannot mix no-panic with other specs in one run');
  const out = [];
  for (const raw of items) {
    const [slug, fn] = raw.split('=');
    if (authored) {
      if (!/^author\.[a-z0-9][a-z0-9_-]{0,40}$/.test(slug)) throw new Error(`bad author spec "${slug}": use author.<op> with lowercase letters, digits, _ or -`);
      if (!fn) throw new Error(`${slug} needs =<rust::path>, the function it states something about`);
      if (!RUST_PATH.test(fn)) throw new Error(`bad function path "${fn}"`);
      out.push({ slug, function: fn });
      continue;
    }
    if (noPanic) {
      if (!fn) throw new Error('no-panic needs =<rust::path>, for example --spec no-panic=escrow::claim');
      if (!RUST_PATH.test(fn)) throw new Error(`bad function path "${fn}"`);
      out.push({ slug: NO_PANIC, function: fn });
      continue;
    }
    const slugs = FAMILIES[slug] ?? [slug];
    if (fn && slugs.length !== 1) throw new Error(`"${slug}" is a family; give one operation with =function`);
    for (const s of slugs) {
      if (!SPECS[s]) throw new Error(`unknown spec "${s}". Offered: ${Object.keys(SPECS).join(', ')}`);
      const func = fn ?? SPECS[s].fn;
      if (!RUST_PATH.test(func)) throw new Error(`bad function path "${func}"`);
      out.push({ slug: s, function: func });
    }
  }
  return out;
}
