-- Deliberate exploit mutation: zero_offset_inflation
-- Bug: the virtual offsets are set to 0. The deposit formula keeps the classic-vault bootstrap branch
-- (mint 1:1 while there is no supply, real or virtual), which never fires in the baseline because
-- vShares = 1. Zero-share rejection is kept.
-- Counterexample: attacker deposits 1 (1 share), donates 3, victim deposits 7 and gets floor(7/4) = 1 share,
-- attacker redeems 1 of 2 shares for floor(11/2) = 5 > 1 + 3.
-- Only the block between the MUTATION markers differs from the compiling baseline (see SHARE_MATH_MUTATIONS).
-- Expected result: Lean 4 REJECTS `first_depositor_attack_no_profit`.

namespace ShareMath.Mutations.ZeroOffsetInflation

-- MUTATION BEGIN
def vA : Nat := 0
def vS : Nat := 0
-- MUTATION END

structure Vault where
  totalAssets : Nat
  totalShares : Nat

def previewDeposit (assets totalAssets totalShares : Nat) : Nat :=
  if totalShares + vS = 0 then assets else assets * (totalShares + vS) / (totalAssets + vA)

def previewRedeem (shares totalAssets totalShares : Nat) : Nat :=
  shares * (totalAssets + vA) / (totalShares + vS)

def deposit (v : Vault) (assets : Nat) : Option (Vault × Nat) :=
  let shares := previewDeposit assets v.totalAssets v.totalShares
  if shares = 0 then none
  else some (⟨v.totalAssets + assets, v.totalShares + shares⟩, shares)

def redeem (v : Vault) (shares : Nat) : Option (Vault × Nat) :=
  let assets := previewRedeem shares v.totalAssets v.totalShares
  if shares ≤ v.totalShares ∧ assets ≤ v.totalAssets then
    some (⟨v.totalAssets - assets, v.totalShares - shares⟩, assets)
  else none

def donate (v : Vault) (d : Nat) : Vault := ⟨v.totalAssets + d, v.totalShares⟩

def afterVictim (v : Vault) (vic : Nat) : Vault :=
  match deposit v vic with
  | some r => r.1
  | none => v

theorem first_depositor_attack_no_profit (a0 d vic s0 out : Nat) (v1 v4 : Vault)
    (h1 : deposit ⟨0, 0⟩ a0 = some (v1, s0))
    (h4 : redeem (afterVictim (donate v1 d) vic) s0 = some (v4, out)) :
    out ≤ a0 + d := by
  unfold deposit at h1
  dsimp only at h1
  split at h1
  · cases h1
  · injection h1 with h1
    injection h1 with hv1 hs0
    subst hv1; subst hs0
    simp only [previewDeposit, vA, vS, Nat.zero_add, Nat.mul_one, Nat.div_one,
      Nat.one_ne_zero, if_false] at h4 ⊢
    unfold afterVictim donate at h4
    dsimp only at h4
    split at h4
    · rename_i r hdep
      unfold deposit at hdep
      dsimp only at hdep
      split at hdep
      · cases hdep
      · injection hdep with hdep
        subst hdep
        unfold redeem at h4
        dsimp only at h4
        split at h4
        · injection h4 with h4
          injection h4 with _ hout
          subst hout
          simp only [previewDeposit, previewRedeem, vA, vS, Nat.add_eq_zero_iff, Nat.one_ne_zero,
            and_false, if_false] at *
          have hfl := Nat.lt_mul_div_succ (vic * (a0 + 1)) (show 0 < a0 + d + 1 by omega)
          generalize vic * (a0 + 1) / (a0 + d + 1) = sv at *
          have : a0 * (a0 + d + vic + 1) / (a0 + sv + 1) < a0 + d + 1 := by
            apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
            grind
          grind
        · cases h4
    · unfold redeem at h4
      dsimp only at h4
      split at h4
      · rename_i hc
        injection h4 with h4
        injection h4 with _ hout
        subst hout
        exact hc.2
      · cases h4

end ShareMath.Mutations.ZeroOffsetInflation
