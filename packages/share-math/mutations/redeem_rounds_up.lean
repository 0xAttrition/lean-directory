-- Deliberate exploit mutation: redeem_rounds_up
-- Bug: previewRedeem rounds the payout UP (ceiling), so each redemption pays out slightly more than the
-- shares are worth and remaining holders lose. Counterexample: vault (assets 10, shares 2, offsets 1/1),
-- redeem 1 pays ceil(1*11/3) = 4 and leaves (6, 1), price 7/2 < 11/3.
-- Only the block between the MUTATION markers differs from the compiling baseline (see SHARE_MATH_MUTATIONS).
-- Expected result: Lean 4 REJECTS `redeem_share_price_nondecreasing`.

namespace ShareMath.Mutations.RedeemRoundsUp

structure Vault where
  totalAssets : Nat
  totalShares : Nat
  vAssets : Nat
  vShares : Nat

-- MUTATION BEGIN
def previewRedeem (shares totalAssets totalShares vAssets vShares : Nat) : Nat :=
  (shares * (totalAssets + vAssets) + (totalShares + vShares - 1)) / (totalShares + vShares)
-- MUTATION END

def redeem (v : Vault) (shares : Nat) : Option (Vault × Nat) :=
  let assets := previewRedeem shares v.totalAssets v.totalShares v.vAssets v.vShares
  if shares ≤ v.totalShares ∧ assets ≤ v.totalAssets then
    some ({ v with totalAssets := v.totalAssets - assets,
                   totalShares := v.totalShares - shares }, assets)
  else none

theorem redeem_share_price_nondecreasing (v v' : Vault) (shares assets : Nat)
    (h : redeem v shares = some (v', assets)) :
    (v.totalAssets + v.vAssets) * (v'.totalShares + v'.vShares) ≤
      (v'.totalAssets + v'.vAssets) * (v.totalShares + v.vShares) := by
  obtain ⟨A, S, va, vs⟩ := v
  have h1 : previewRedeem shares A S va vs * (S + vs) ≤ shares * (A + va) := by
    unfold previewRedeem; exact Nat.div_mul_le_self _ _
  unfold redeem at h
  dsimp only at h ⊢
  generalize previewRedeem shares A S va vs = a at *
  split at h
  · rename_i hg
    injection h with h
    injection h with hv ha
    subst hv; subst ha
    obtain ⟨hs, ha⟩ := hg
    obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le hs
    obtain ⟨A', rfl⟩ := Nat.exists_eq_add_of_le ha
    simp only [Nat.add_sub_cancel_left]
    grind
  · cases h

end ShareMath.Mutations.RedeemRoundsUp
