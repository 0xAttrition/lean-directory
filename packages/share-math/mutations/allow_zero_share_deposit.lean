-- Deliberate exploit mutation: allow_zero_share_deposit
-- Bug: deposit accepts a deposit that mints 0 shares (the zero-share check is removed).
-- Astra's counterexample (offsets 1/1): attacker deposits 1 (1 share) and donates 3; six victims each deposit
-- 1 and receive floor(1 * 2 / A) = 0 shares; attacker redeems its 1 share for floor(1 * 11 / 2) = 5 > 4.
-- Only the block between the MUTATION markers differs from the compiling baseline (see SHARE_MATH_MUTATIONS).
-- Expected result: Lean 4 REJECTS `zero_share_deposit_rejected` and `astra_sequence_no_profit`.

namespace ShareMath.Mutations.AllowZeroShareDeposit

structure Vault where
  totalAssets : Nat
  totalShares : Nat
  vAssets : Nat
  vShares : Nat
  deriving DecidableEq

def previewDeposit (assets totalAssets totalShares vAssets vShares : Nat) : Nat :=
  assets * (totalShares + vShares) / (totalAssets + vAssets)

def previewRedeem (shares totalAssets totalShares vAssets vShares : Nat) : Nat :=
  shares * (totalAssets + vAssets) / (totalShares + vShares)

-- MUTATION BEGIN
def deposit (v : Vault) (assets : Nat) : Option (Vault × Nat) :=
  let shares := previewDeposit assets v.totalAssets v.totalShares v.vAssets v.vShares
  some ({ v with totalAssets := v.totalAssets + assets,
                 totalShares := v.totalShares + shares }, shares)
-- MUTATION END

def redeem (v : Vault) (shares : Nat) : Option (Vault × Nat) :=
  let assets := previewRedeem shares v.totalAssets v.totalShares v.vAssets v.vShares
  if shares ≤ v.totalShares ∧ assets ≤ v.totalAssets then
    some ({ v with totalAssets := v.totalAssets - assets,
                   totalShares := v.totalShares - shares }, assets)
  else none

def depositOrSkip (v : Vault) (assets : Nat) : Vault :=
  match deposit v assets with
  | some r => r.1
  | none => v

theorem zero_share_deposit_rejected (v : Vault) (assets : Nat)
    (h : previewDeposit assets v.totalAssets v.totalShares v.vAssets v.vShares = 0) :
    deposit v assets = none := by
  simp [deposit, h]

-- Attacker: deposit 1, donate 3. Six victims deposit 1 each. Attacker redeems 1 share.
theorem astra_sequence_no_profit :
    let v1 := depositOrSkip ⟨0, 0, 1, 1⟩ 1
    let v2 : Vault := { v1 with totalAssets := v1.totalAssets + 3 }
    let v3 := (List.replicate 6 1).foldl depositOrSkip v2
    ((redeem v3 1).map Prod.snd).getD 0 ≤ 1 + 3 := by
  decide

end ShareMath.Mutations.AllowZeroShareDeposit
