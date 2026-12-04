-- Deliberate exploit mutation: withdraw_rounds_down
-- Bug: previewWithdraw rounds the shares burned DOWN (floor), so a withdrawer takes assets without burning
-- enough shares and the share price of remaining holders falls. Counterexample: vault (assets 10, shares 1,
-- offsets 1/1), withdraw 5 burns floor(5*2/11) = 0 shares.
-- Only the block between the MUTATION markers differs from the compiling baseline (see SHARE_MATH_MUTATIONS).
-- Expected result: Lean 4 REJECTS `withdraw_share_price_nondecreasing`.

namespace ShareMath.Mutations.WithdrawRoundsDown

structure Vault where
  totalAssets : Nat
  totalShares : Nat
  vAssets : Nat
  vShares : Nat

-- MUTATION BEGIN
def previewWithdraw (assets totalAssets totalShares vAssets vShares : Nat) : Nat :=
  assets * (totalShares + vShares) / (totalAssets + vAssets)
-- MUTATION END

def withdraw (v : Vault) (assets : Nat) : Option (Vault × Nat) :=
  let shares := previewWithdraw assets v.totalAssets v.totalShares v.vAssets v.vShares
  if assets ≤ v.totalAssets ∧ shares ≤ v.totalShares then
    some ({ v with totalAssets := v.totalAssets - assets,
                   totalShares := v.totalShares - shares }, shares)
  else none

theorem withdraw_share_price_nondecreasing (v v' : Vault) (assets shares : Nat)
    (hva : 0 < v.vAssets) (h : withdraw v assets = some (v', shares)) :
    (v.totalAssets + v.vAssets) * (v'.totalShares + v'.vShares) ≤
      (v'.totalAssets + v'.vAssets) * (v.totalShares + v.vShares) := by
  obtain ⟨A, S, va, vs⟩ := v
  have h1 : assets * (S + vs) ≤ previewWithdraw assets A S va vs * (A + va) := by
    have := Nat.lt_mul_div_succ (assets * (S + vs) + (A + va - 1)) (show 0 < A + va by dsimp only at hva; omega)
    unfold previewWithdraw
    grind
  unfold withdraw at h
  dsimp only at h hva ⊢
  generalize previewWithdraw assets A S va vs = s at *
  split at h
  · rename_i hg
    injection h with h
    injection h with hv hs
    subst hv; subst hs
    obtain ⟨ha, hs⟩ := hg
    obtain ⟨A', rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le hs
    simp only [Nat.add_sub_cancel_left]
    grind
  · cases h

end ShareMath.Mutations.WithdrawRoundsDown
