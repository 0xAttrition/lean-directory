import ShareMath.Conversion

/-!
# ShareMath.Traces

Arbitrary sequences of vault operations, including donations (direct token
transfers into the vault, which anyone can make). A rejected operation leaves
the vault unchanged, as a failed Solana transaction does.
-/

namespace ShareMath

/-- One vault operation. `donate` models a plain token transfer into the vault account. -/
inductive VaultOp where
  | deposit (assets : Nat)
  | mint (shares : Nat)
  | withdraw (assets : Nat)
  | redeem (shares : Nat)
  | donate (assets : Nat)
  deriving Repr, DecidableEq

/-- Apply one operation; a rejected operation is a no-op. -/
def applyOp (v : Vault) : VaultOp → Vault
  | .deposit a => match ShareMath.deposit v a with | some r => r.1 | none => v
  | .mint s => match ShareMath.mint v s with | some r => r.1 | none => v
  | .withdraw a => match ShareMath.withdraw v a with | some r => r.1 | none => v
  | .redeem s => match ShareMath.redeem v s with | some r => r.1 | none => v
  | .donate a => { v with totalAssets := v.totalAssets + a }

/-- Run a list of operations left to right. -/
def runOps (v : Vault) (ops : List VaultOp) : Vault := ops.foldl applyOp v

/-- The empty vault with the given virtual offsets. -/
def emptyVault (vAssets vShares : Nat) : Vault := ⟨0, 0, vAssets, vShares⟩

private def PriceLE (v w : Vault) : Prop :=
  (v.totalAssets + v.vAssets) * (w.totalShares + w.vShares) ≤
    (w.totalAssets + w.vAssets) * (v.totalShares + v.vShares)

private theorem priceLE_refl (v : Vault) : PriceLE v v := by
  unfold PriceLE; grind

private theorem priceLE_trans (u v w : Vault) (hv : 0 < v.totalShares + v.vShares)
    (h1 : PriceLE u v) (h2 : PriceLE v w) : PriceLE u w := by
  unfold PriceLE at *
  generalize u.totalAssets + u.vAssets = x0 at *
  generalize u.totalShares + u.vShares = y0 at *
  generalize v.totalAssets + v.vAssets = x1 at *
  generalize v.totalShares + v.vShares = y1 at *
  generalize w.totalAssets + w.vAssets = x2 at *
  generalize w.totalShares + w.vShares = y2 at *
  have : y1 * (x0 * y2) ≤ y1 * (x2 * y0) := by
    have e1 : y1 * (x0 * y2) = (x0 * y1) * y2 := by grind
    have e2 : y1 * (x2 * y0) = (x2 * y1) * y0 := by grind
    rw [e1, e2]
    calc x0 * y1 * y2 ≤ x1 * y0 * y2 := Nat.mul_le_mul_right _ h1
      _ = (x1 * y2) * y0 := by grind
      _ ≤ (x2 * y1) * y0 := Nat.mul_le_mul_right _ h2
  exact Nat.le_of_mul_le_mul_left this hv

private theorem applyOp_offsets (v : Vault) (op : VaultOp) :
    (applyOp v op).vAssets = v.vAssets ∧ (applyOp v op).vShares = v.vShares := by
  cases op <;> simp only [applyOp, deposit, mint, withdraw, redeem] <;> (repeat split) <;> simp_all <;>
    (rename_i h; obtain ⟨_, rfl⟩ := h; exact ⟨rfl, rfl⟩)

private theorem runOps_offsets (v : Vault) (ops : List VaultOp) :
    (runOps v ops).vAssets = v.vAssets ∧ (runOps v ops).vShares = v.vShares := by
  induction ops generalizing v with
  | nil => exact ⟨rfl, rfl⟩
  | cons op rest ih =>
    simp only [runOps, List.foldl] at *
    obtain ⟨h1, h2⟩ := ih (applyOp v op)
    obtain ⟨h3, h4⟩ := applyOp_offsets v op
    exact ⟨h1.trans h3, h2.trans h4⟩

private theorem applyOp_price (v : Vault) (op : VaultOp)
    (hva : 0 < v.vAssets) (hvs : 0 < v.vShares) : PriceLE v (applyOp v op) := by
  cases op with
  | deposit a =>
    simp only [applyOp]
    split
    · rename_i r h
      exact deposit_share_price_nondecreasing v r.1 a r.2 h
    · exact priceLE_refl v
  | mint s =>
    simp only [applyOp]
    split
    · rename_i r h
      exact mint_share_price_nondecreasing v r.1 s r.2 hvs h
    · exact priceLE_refl v
  | withdraw a =>
    simp only [applyOp]
    split
    · rename_i r h
      exact withdraw_share_price_nondecreasing v r.1 a r.2 hva h
    · exact priceLE_refl v
  | redeem s =>
    simp only [applyOp]
    split
    · rename_i r h
      exact redeem_share_price_nondecreasing v r.1 s r.2 h
    · exact priceLE_refl v
  | donate a =>
    simp only [applyOp, PriceLE]
    grind

private theorem runOps_price (v : Vault) (ops : List VaultOp)
    (hva : 0 < v.vAssets) (hvs : 0 < v.vShares) : PriceLE v (runOps v ops) := by
  induction ops generalizing v with
  | nil => exact priceLE_refl v
  | cons op rest ih =>
    simp only [runOps, List.foldl] at *
    obtain ⟨h1, h2⟩ := applyOp_offsets v op
    have hstep := applyOp_price v op hva hvs
    have hrest := ih (applyOp v op) (by omega) (by omega)
    exact priceLE_trans _ _ _ (by omega) hstep hrest

/-- Over any sequence of deposits, mints, withdrawals, redemptions and donations, the share price
`(totalAssets + vAssets) / (totalShares + vShares)` at the end is at least the price at the start. -/
theorem trace_preserves_share_price (v : Vault) (ops : List VaultOp)
    (hva : 0 < v.vAssets) (hvs : 0 < v.vShares) :
    (v.totalAssets + v.vAssets) * ((runOps v ops).totalShares + (runOps v ops).vShares) ≤
      ((runOps v ops).totalAssets + (runOps v ops).vAssets) * (v.totalShares + v.vShares) :=
  runOps_price v ops hva hvs

/-- Every state reachable from an empty vault keeps real shares backed at the initial rate:
`totalShares * vAssets ≤ totalAssets * vShares`. -/
theorem trace_preserves_ratio_invariant (vAssets vShares : Nat) (ops : List VaultOp)
    (hva : 0 < vAssets) (hvs : 0 < vShares) :
    (runOps (emptyVault vAssets vShares) ops).totalShares * (runOps (emptyVault vAssets vShares) ops).vAssets ≤
      (runOps (emptyVault vAssets vShares) ops).totalAssets * (runOps (emptyVault vAssets vShares) ops).vShares := by
  have h := trace_preserves_share_price (emptyVault vAssets vShares) ops hva hvs
  have ho := runOps_offsets (emptyVault vAssets vShares) ops
  generalize runOps (emptyVault vAssets vShares) ops = w at h ho ⊢
  obtain ⟨A, S, va, vs⟩ := w
  simp only [emptyVault] at h ho ⊢
  obtain ⟨rfl, rfl⟩ := ho
  grind

/-- In any state reachable from an empty vault, redeeming at most the outstanding shares
quotes a payout no larger than the vault's real assets. -/
theorem redeem_le_total_assets_reachable (vAssets vShares shares : Nat) (ops : List VaultOp)
    (hva : 0 < vAssets) (hvs : 0 < vShares)
    (hs : shares ≤ (runOps (emptyVault vAssets vShares) ops).totalShares) :
    previewRedeem shares (runOps (emptyVault vAssets vShares) ops).totalAssets
      (runOps (emptyVault vAssets vShares) ops).totalShares
      (runOps (emptyVault vAssets vShares) ops).vAssets
      (runOps (emptyVault vAssets vShares) ops).vShares ≤
      (runOps (emptyVault vAssets vShares) ops).totalAssets := by
  have hr := trace_preserves_ratio_invariant vAssets vShares ops hva hvs
  obtain ⟨_, h2⟩ := runOps_offsets (emptyVault vAssets vShares) ops
  generalize runOps (emptyVault vAssets vShares) ops = w at *
  obtain ⟨A, S, va, vs⟩ := w
  simp only [emptyVault] at h2 hr hs ⊢
  unfold previewRedeem mulDivFloor
  have hm := Nat.mul_le_mul_right (A + va) hs
  apply Nat.div_le_of_le_mul
  grind

end ShareMath
