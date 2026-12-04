-- Deliberate exploit mutation: deposit_rounds_up
-- Bug: previewDeposit rounds shares UP (ceiling) instead of down, so a depositor is credited with value
-- that existing holders pay for. Counterexample: vault (assets 10, shares 1, offsets 1/1), deposit 1 mints
-- 1 share, which redeems for 4.
-- Only the block between the MUTATION markers differs from the compiling baseline (see SHARE_MATH_MUTATIONS).
-- Expected result: Lean 4 REJECTS `deposit_then_redeem_no_profit`.

namespace ShareMath.Mutations.DepositRoundsUp

-- MUTATION BEGIN
def previewDeposit (assets totalAssets totalShares vAssets vShares : Nat) : Nat :=
  (assets * (totalShares + vShares) + (totalAssets + vAssets - 1)) / (totalAssets + vAssets)
-- MUTATION END

def previewRedeem (shares totalAssets totalShares vAssets vShares : Nat) : Nat :=
  shares * (totalAssets + vAssets) / (totalShares + vShares)

theorem deposit_then_redeem_no_profit (assets totalAssets totalShares vAssets vShares : Nat) :
    previewRedeem (previewDeposit assets totalAssets totalShares vAssets vShares)
      (totalAssets + assets)
      (totalShares + previewDeposit assets totalAssets totalShares vAssets vShares)
      vAssets vShares ≤ assets := by
  have h1 : previewDeposit assets totalAssets totalShares vAssets vShares * (totalAssets + vAssets) ≤
      assets * (totalShares + vShares) := by
    unfold previewDeposit; exact Nat.div_mul_le_self _ _
  unfold previewRedeem
  generalize previewDeposit assets totalAssets totalShares vAssets vShares = s at *
  apply Nat.div_le_of_le_mul
  grind

end ShareMath.Mutations.DepositRoundsUp
