import ShareMath.MulDiv

/-!
# ShareMath.Conversion

ERC-4626-style share conversion with virtual assets and virtual shares
(`vAssets`, `vShares`). Every conversion rounds in the vault's favour:

* `previewDeposit` (assets in, shares out): floor
* `previewMint`    (shares out, assets in): ceiling
* `previewWithdraw` (assets out, shares burned): ceiling
* `previewRedeem`  (shares burned, assets out): floor

The state-changing `deposit` rejects any deposit that would mint 0 shares.
-/

namespace ShareMath

/-- Vault accounting. `vAssets` and `vShares` are the virtual offsets; they never change. -/
structure Vault where
  totalAssets : Nat
  totalShares : Nat
  vAssets : Nat
  vShares : Nat
  deriving Repr, DecidableEq

/-- Shares minted for `assets` (floor). -/
def previewDeposit (assets totalAssets totalShares vAssets vShares : Nat) : Nat :=
  mulDivFloor assets (totalShares + vShares) (totalAssets + vAssets)

/-- Assets charged to mint `shares` (ceiling). -/
def previewMint (shares totalAssets totalShares vAssets vShares : Nat) : Nat :=
  mulDivCeil shares (totalAssets + vAssets) (totalShares + vShares)

/-- Shares burned to withdraw `assets` (ceiling). -/
def previewWithdraw (assets totalAssets totalShares vAssets vShares : Nat) : Nat :=
  mulDivCeil assets (totalShares + vShares) (totalAssets + vAssets)

/-- Assets paid out for redeeming `shares` (floor). -/
def previewRedeem (shares totalAssets totalShares vAssets vShares : Nat) : Nat :=
  mulDivFloor shares (totalAssets + vAssets) (totalShares + vShares)

/-- Deposit `assets`; rejected when the deposit would mint 0 shares. Returns shares minted. -/
def deposit (v : Vault) (assets : Nat) : Option (Vault × Nat) :=
  let shares := previewDeposit assets v.totalAssets v.totalShares v.vAssets v.vShares
  if shares = 0 then none
  else some ({ v with totalAssets := v.totalAssets + assets,
                      totalShares := v.totalShares + shares }, shares)

/-- Mint exactly `shares`. Returns assets charged. -/
def mint (v : Vault) (shares : Nat) : Option (Vault × Nat) :=
  let assets := previewMint shares v.totalAssets v.totalShares v.vAssets v.vShares
  some ({ v with totalAssets := v.totalAssets + assets,
                 totalShares := v.totalShares + shares }, assets)

/-- Withdraw exactly `assets`. Rejected if it exceeds vault assets or burns more shares than exist. Returns shares burned. -/
def withdraw (v : Vault) (assets : Nat) : Option (Vault × Nat) :=
  let shares := previewWithdraw assets v.totalAssets v.totalShares v.vAssets v.vShares
  if assets ≤ v.totalAssets ∧ shares ≤ v.totalShares then
    some ({ v with totalAssets := v.totalAssets - assets,
                   totalShares := v.totalShares - shares }, shares)
  else none

/-- Redeem exactly `shares`. Rejected if it exceeds supply or the payout exceeds vault assets. Returns assets paid. -/
def redeem (v : Vault) (shares : Nat) : Option (Vault × Nat) :=
  let assets := previewRedeem shares v.totalAssets v.totalShares v.vAssets v.vShares
  if shares ≤ v.totalShares ∧ assets ≤ v.totalAssets then
    some ({ v with totalAssets := v.totalAssets - assets,
                   totalShares := v.totalShares - shares }, assets)
  else none

private theorem floor_mul_le (n d : Nat) : n / d * d ≤ n := Nat.div_mul_le_self n d

private theorem lt_floor_succ (n d : Nat) (hd : 0 < d) : n < d * (n / d + 1) :=
  Nat.lt_mul_div_succ n hd

private theorem ceil_mul_ge (n d : Nat) (hd : 0 < d) : n ≤ (n + (d - 1)) / d * d := by
  have h := lt_floor_succ (n + (d - 1)) d hd
  have e : d * ((n + (d - 1)) / d + 1) = (n + (d - 1)) / d * d + d := by
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm]
  omega

private theorem le_floor (x n d : Nat) (hd : 0 < d) (h : x * d ≤ n) : x ≤ n / d :=
  (Nat.le_div_iff_mul_le hd).mpr h

private theorem floor_le (x n d : Nat) (h : n ≤ x * d) : n / d ≤ x :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm]; exact h)

/-- Depositing and immediately redeeming the minted shares never returns more than was deposited. -/
theorem deposit_then_redeem_no_profit (assets totalAssets totalShares vAssets vShares : Nat) :
    previewRedeem (previewDeposit assets totalAssets totalShares vAssets vShares)
      (totalAssets + assets)
      (totalShares + previewDeposit assets totalAssets totalShares vAssets vShares)
      vAssets vShares ≤ assets := by
  unfold previewRedeem previewDeposit mulDivFloor
  generalize hs : assets * (totalShares + vShares) / (totalAssets + vAssets) = s
  have h1 : s * (totalAssets + vAssets) ≤ assets * (totalShares + vShares) := by
    rw [← hs]; exact floor_mul_le _ _
  apply floor_le
  grind

/-- Minting `shares` charges enough assets that depositing them back would mint at least `shares`. -/
theorem mint_ceil_ge_deposit_assets (shares totalAssets totalShares vAssets vShares : Nat)
    (hva : 0 < vAssets) (hvs : 0 < vShares) :
    shares ≤ previewDeposit (previewMint shares totalAssets totalShares vAssets vShares)
      totalAssets totalShares vAssets vShares := by
  unfold previewDeposit previewMint mulDivFloor mulDivCeil
  have h := ceil_mul_ge (shares * (totalAssets + vAssets)) (totalShares + vShares) (by omega)
  apply le_floor _ _ _ (by omega)
  grind

/-- Withdrawing `assets` burns at least as many shares as would redeem for `assets`. -/
theorem withdraw_burns_at_least_redeem_shares (assets totalAssets totalShares vAssets vShares : Nat)
    (hva : 0 < vAssets) (hvs : 0 < vShares) :
    assets ≤ previewRedeem (previewWithdraw assets totalAssets totalShares vAssets vShares)
      totalAssets totalShares vAssets vShares := by
  unfold previewRedeem previewWithdraw mulDivFloor mulDivCeil
  have h := ceil_mul_ge (assets * (totalShares + vShares)) (totalAssets + vAssets) (by omega)
  apply le_floor _ _ _ (by omega)
  grind

/-- A deposit that would mint 0 shares is rejected. -/
theorem zero_share_deposit_rejected (v : Vault) (assets : Nat)
    (h : previewDeposit assets v.totalAssets v.totalShares v.vAssets v.vShares = 0) :
    deposit v assets = none := by
  simp [deposit, h]

/-- Deposit never lowers the share price `(totalAssets + vAssets) / (totalShares + vShares)`. -/
theorem deposit_share_price_nondecreasing (v v' : Vault) (assets shares : Nat)
    (h : deposit v assets = some (v', shares)) :
    (v.totalAssets + v.vAssets) * (v'.totalShares + v'.vShares) ≤
      (v'.totalAssets + v'.vAssets) * (v.totalShares + v.vShares) := by
  unfold deposit at h
  dsimp only at h
  split at h
  · cases h
  · injection h with h
    injection h with hv hs
    subst hv; subst hs
    have h1 := floor_mul_le (assets * (v.totalShares + v.vShares)) (v.totalAssets + v.vAssets)
    simp only [previewDeposit, mulDivFloor] at *
    grind

/-- Mint never lowers the share price. -/
theorem mint_share_price_nondecreasing (v v' : Vault) (shares assets : Nat)
    (hvs : 0 < v.vShares) (h : mint v shares = some (v', assets)) :
    (v.totalAssets + v.vAssets) * (v'.totalShares + v'.vShares) ≤
      (v'.totalAssets + v'.vAssets) * (v.totalShares + v.vShares) := by
  unfold mint at h
  dsimp only at h
  injection h with h
  injection h with hv ha
  subst hv; subst ha
  have h1 := ceil_mul_ge (shares * (v.totalAssets + v.vAssets)) (v.totalShares + v.vShares) (by omega)
  simp only [previewMint, mulDivCeil] at *
  grind

/-- Withdraw never lowers the share price. -/
theorem withdraw_share_price_nondecreasing (v v' : Vault) (assets shares : Nat)
    (hva : 0 < v.vAssets) (h : withdraw v assets = some (v', shares)) :
    (v.totalAssets + v.vAssets) * (v'.totalShares + v'.vShares) ≤
      (v'.totalAssets + v'.vAssets) * (v.totalShares + v.vShares) := by
  obtain ⟨A, S, va, vs⟩ := v
  unfold withdraw previewWithdraw mulDivCeil at h
  dsimp only at h hva ⊢
  split at h
  · rename_i hg
    injection h with h
    injection h with hv hs
    subst hv; subst hs
    have h1 := ceil_mul_ge (assets * (S + vs)) (A + va) (by omega)
    generalize (assets * (S + vs) + (A + va - 1)) / (A + va) = s at *
    obtain ⟨ha, hs⟩ := hg
    obtain ⟨A', rfl⟩ := Nat.exists_eq_add_of_le ha
    obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le hs
    simp only [Nat.add_sub_cancel_left]
    grind
  · cases h

/-- Redeem never lowers the share price. -/
theorem redeem_share_price_nondecreasing (v v' : Vault) (shares assets : Nat)
    (h : redeem v shares = some (v', assets)) :
    (v.totalAssets + v.vAssets) * (v'.totalShares + v'.vShares) ≤
      (v'.totalAssets + v'.vAssets) * (v.totalShares + v.vShares) := by
  obtain ⟨A, S, va, vs⟩ := v
  unfold redeem previewRedeem mulDivFloor at h
  dsimp only at h ⊢
  split at h
  · rename_i hg
    injection h with h
    injection h with hv ha
    subst hv; subst ha
    have h1 := floor_mul_le (shares * (A + va)) (S + vs)
    generalize shares * (A + va) / (S + vs) = a at *
    obtain ⟨hs, ha⟩ := hg
    obtain ⟨S', rfl⟩ := Nat.exists_eq_add_of_le hs
    obtain ⟨A', rfl⟩ := Nat.exists_eq_add_of_le ha
    simp only [Nat.add_sub_cancel_left]
    grind
  · cases h

/-- A depositor's rounding loss, measured in assets times share supply, is below the price of one share:
`assets * (totalShares + vShares) - shares * (totalAssets + vAssets) < totalAssets + vAssets`. -/
theorem deposit_loss_lt_one_share (assets totalAssets totalShares vAssets vShares : Nat)
    (hva : 0 < vAssets) :
    assets * (totalShares + vShares) -
      previewDeposit assets totalAssets totalShares vAssets vShares * (totalAssets + vAssets) <
      totalAssets + vAssets := by
  unfold previewDeposit mulDivFloor
  have h := lt_floor_succ (assets * (totalShares + vShares)) (totalAssets + vAssets) (by omega)
  generalize assets * (totalShares + vShares) / (totalAssets + vAssets) = s at *
  grind

end ShareMath
