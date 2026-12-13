import SplStakePoolCore
open Aeneas Aeneas.Std Result spl_stake_pool_core

namespace B029

theorem cast128 (x : Std.U64) : (UScalar.cast .U128 x).val = x.val := by
  rw [UScalar.cast_val_eq]; have := x.hBounds; simp [UScalarTy.numBits] at *; omega

theorem mul128 (a b : Std.U64) :
    ∃ z, U128.checked_mul (UScalar.cast .U128 a) (UScalar.cast .U128 b) = some z ∧ z.val = a.val * b.val := by
  have h := U128.checked_mul_bv_spec (UScalar.cast .U128 a) (UScalar.cast .U128 b)
  have ha := a.hBounds; have hb := b.hBounds
  simp only [cast128] at h
  split at h
  · exact ⟨_, ‹_›, h.2.1⟩
  · exfalso; simp [U128.max, U128.numBits, UScalarTy.numBits] at h ha hb
    have : a.val * b.val ≤ (2^64-1)*(2^64-1) := Nat.mul_le_mul (by omega) (by omega)
    omega

theorem div128 (x y : Std.U128) (hy : y.val ≠ 0) :
    ∃ z, U128.checked_div x y = some z ∧ z.val = x.val / y.val := by
  have h := U128.checked_div_bv_spec x y
  split at h
  · exact ⟨_, ‹_›, h.2.1⟩
  · exact absurd h hy

theorem tryU64 (q : Std.U128) :
    U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from q >>= core.result.Result.ok =
      ok (if q.val ≤ U64.max then some (UScalar.cast .U64 q) else none) := by
  simp only [U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar]
  by_cases hq : q.val ≤ U64.max
  · simp [hq, core.result.Result.ok]
  · simp [hq, core.result.Result.ok]

theorem castU64_val (q : Std.U128) (hq : q.val ≤ U64.max) : (UScalar.cast .U64 q).val = q.val := by
  rw [UScalar.cast_val_eq]; simp [U64.max, U64.numBits, UScalarTy.numBits] at *; omega

theorem val_ne_zero {x : Std.U64} (h : ¬ x = 0#u64) : x.val ≠ 0 := by
  intro h0; apply h; apply UScalar.eq_of_val_eq; simpa using h0

/-- Deposit: pool's current branches, by value. -/
theorem deposit_some (p : state.StakePool) (d t : Std.U64)
    (h : state.StakePool.calc_pool_tokens_for_deposit p d = ok (some t)) :
    ((p.total_lamports.val = 0 ∨ p.pool_token_supply.val = 0) → t = d) ∧
    (p.total_lamports.val ≠ 0 → p.pool_token_supply.val ≠ 0 →
      t.val = d.val * p.pool_token_supply.val / p.total_lamports.val) := by
  unfold state.StakePool.calc_pool_tokens_for_deposit at h
  split_ifs at h with hL hS
  · simp at h; subst h; refine ⟨fun _ => rfl, fun h1 _ => ?_⟩; simp [hL] at h1
  · simp at h; subst h; refine ⟨fun _ => rfl, fun _ h2 => ?_⟩; simp [hS] at h2
  · have hL0 := val_ne_zero hL
    have hS0 := val_ne_zero hS
    obtain ⟨z, hz, hzv⟩ := mul128 d p.pool_token_supply
    have hL1 : (UScalar.cast .U128 p.total_lamports).val ≠ 0 := by rw [cast128]; exact hL0
    obtain ⟨q, hq', hqv⟩ := div128 z _ hL1
    simp [lift, hz, hq', core.option.Option.Insts.CoreOpsTry_traitTry.branch,
      U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar] at h
    refine ⟨fun h' => by omega, fun _ _ => ?_⟩
    split_ifs at h with hb
    · simp [core.result.Result.ok] at h; subst h; rw [castU64_val _ hb, hqv, hzv, cast128]
    · simp [core.result.Result.ok] at h

/-- Withdraw: by value. -/
theorem withdraw_some (p : state.StakePool) (t w : Std.U64)
    (h : state.StakePool.calc_lamports_withdraw_amount p t = ok (some w)) :
    w.val = t.val * p.total_lamports.val / p.pool_token_supply.val := by
  unfold state.StakePool.calc_lamports_withdraw_amount at h
  obtain ⟨z, hz, hzv⟩ := mul128 t p.total_lamports
  simp [lift, hz, core.option.Option.Insts.CoreOpsTry_traitTry.branch] at h
  split_ifs at h with hlt hd
  · simp at h; subst h; simp
    have : z.val < (UScalar.cast .U128 p.pool_token_supply).val := hlt
    rw [hzv, cast128] at this; exact Or.inr this
  · simp at h; subst h; simp
    have : (UScalar.cast .U128 p.pool_token_supply).val = 0 := by rw [hd]; rfl
    rw [cast128] at this; simp [this]
  · have hd1 : (UScalar.cast .U128 p.pool_token_supply).val ≠ 0 := by
      intro h0; apply hd; apply UScalar.eq_of_val_eq; simpa using h0
    obtain ⟨q, hq', hqv⟩ := div128 z _ hd1
    simp [hq', U64.Insts.CoreConvertTryFromU128TryFromIntError.try_from, core.num.tryFromUScalar] at h
    split_ifs at h with hb
    · simp [core.result.Result.ok] at h; subst h; rw [castU64_val _ hb, hqv, hzv, cast128]
    · simp [core.result.Result.ok] at h

/-- The round-trip inequality in plain numbers. -/
theorem roundtrip_nat (L S d t w : Nat) (ht : t * L ≤ d * S) (hpos : 0 < S + t)
    (hw : w = t * (L + d) / (S + t)) : w ≤ d := by
  subst hw
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_add, Nat.mul_comm (S + t) d, Nat.mul_add, Nat.mul_comm t d]
  omega

/-- Guess at b-029: deposit d, pool grows by d lamports and t tokens, withdraw t: get ≤ d.
Excludes the one bad case (lamports > 0 but supply = 0 mints 1:1). -/
theorem roundtrip (p p' : state.StakePool) (d t w : Std.U64)
    (hdep : state.StakePool.calc_pool_tokens_for_deposit p d = ok (some t))
    (hL' : p'.total_lamports.val = p.total_lamports.val + d.val)
    (hS' : p'.pool_token_supply.val = p.pool_token_supply.val + t.val)
    (hok : p.total_lamports.val = 0 ∨ p.pool_token_supply.val ≠ 0)
    (hwd : state.StakePool.calc_lamports_withdraw_amount p' t = ok (some w)) :
    w.val ≤ d.val := by
  have ⟨h1, h2⟩ := deposit_some p d t hdep
  have hw := withdraw_some p' t w hwd
  rw [hL', hS'] at hw
  by_cases hL : p.total_lamports.val = 0
  · have := h1 (Or.inl hL); subst this
    rw [hw, hL, Nat.zero_add]
    rcases Nat.eq_zero_or_pos t.val with h0 | h0
    · simp [h0]
    · apply Nat.div_le_of_le_mul; rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ (by omega)
  · have hS : p.pool_token_supply.val ≠ 0 := by omega
    have ht := h2 hL hS
    rcases Nat.eq_zero_or_pos (p.pool_token_supply.val + t.val) with h0 | h0
    · rw [hw, h0]; simp
    · refine roundtrip_nat _ _ _ _ _ ?_ h0 hw
      rw [ht]
      calc d.val * p.pool_token_supply.val / p.total_lamports.val * p.total_lamports.val
          ≤ d.val * p.pool_token_supply.val := Nat.div_mul_le_self _ _

end B029

theorem spl_stake_pool_core.state.StakePool.deposit_then_withdraw_no_profit
    (pool pool' : spl_stake_pool_core.state.StakePool) (lamports tokens out : Aeneas.Std.U64)
    (hempty : pool.pool_token_supply.val = 0 → pool.total_lamports.val = 0)
    (hdeposit : spl_stake_pool_core.state.StakePool.calc_pool_tokens_for_deposit pool lamports =
      Aeneas.Std.Result.ok (some tokens))
    (hlamports : pool'.total_lamports.val = pool.total_lamports.val + lamports.val)
    (hsupply : pool'.pool_token_supply.val = pool.pool_token_supply.val + tokens.val)
    (hwithdraw : spl_stake_pool_core.state.StakePool.calc_lamports_withdraw_amount pool' tokens =
      Aeneas.Std.Result.ok (some out)) :
    out.val ≤ lamports.val := by
  apply B029.roundtrip pool pool' lamports tokens out hdeposit hlamports hsupply _ hwithdraw
  by_cases h : pool.pool_token_supply.val = 0
  · exact Or.inl (hempty h)
  · exact Or.inr h
