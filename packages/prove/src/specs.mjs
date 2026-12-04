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
};

// Family slugs expand to every operation in the family.
export const FAMILIES = {
  'token-vault': ['token-vault.withdraw', 'token-vault.deposit'],
  'vault-specs': ['token-vault.withdraw', 'token-vault.deposit', 'fee-split.split', 'escrow.settle', 'escrow.cancel', 'timelock.claim'],
  'escrow': ['escrow.settle', 'escrow.cancel'],
  'timelock': ['timelock.claim'],
  'fee-split': ['fee-split.split'],
  'share-math': ['share-math.deposit', 'share-math.redeem'],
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
