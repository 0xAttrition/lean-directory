/- Spec family `stake-pool`: SPL Stake Pool's pool-token maths (`program/src/state.rs` at
`26ca9dd11d4d562703b52383cd18881b37454e69`) against `ShareMath.StakePool`.
Rust shape (upstream signatures): `Fee { denominator: u64, numerator: u64 }` with
`Fee::apply(&self, amt: u64) -> Option<u128>`, and `StakePool` methods taking `&self` and a `u64`
(none for `get_lamports_per_pool_token`) and returning `Option<u64>`.
Each statement says the function never panics and gives its exact `Option` result for every input. -/
import ProveLib.AmmConstantProduct
import ShareMath.StakePool
open Aeneas Aeneas.Std Aeneas.Std.WP Result

set_option hygiene false in
/-- `Fee::apply(fee, amt)` never panics and always returns `Some(⌈amt * num / den⌉)` (`0` when `den = 0`). -/
macro "refines_stake_pool_fee_apply" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ fee amt, $f fee amt ⦃ o => Option.map (fun x => x.val) o =
      some (ShareMath.StakePool.feeApply fee.numerator.val fee.denominator.val amt.val) ⦄ := $pf)

set_option hygiene false in
/-- `calc_pool_tokens_for_deposit(p, lamports)` never panics and returns `poolTokensForDeposit`. -/
macro "refines_stake_pool_deposit" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ p x, $f p x ⦃ o => Option.map (fun x => x.val) o =
      ShareMath.StakePool.poolTokensForDeposit p.total_lamports.val p.pool_token_supply.val x.val ⦄ := $pf)

set_option hygiene false in
/-- `calc_lamports_withdraw_amount(p, tokens)` never panics and returns `lamportsWithdrawAmount`. -/
macro "refines_stake_pool_withdraw" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ p x, $f p x ⦃ o => Option.map (fun x => x.val) o =
      ShareMath.StakePool.lamportsWithdrawAmount p.total_lamports.val p.pool_token_supply.val x.val ⦄ := $pf)

set_option hygiene false in
/-- `calc_pool_tokens_{stake,sol}_referral_fee(p, fee)` never panics and returns `referralFee` at the
percentage held in the named `u8` field. -/
macro "refines_stake_pool_referral_fee" fld:ident thm:ident f:ident ":=" pf:term : command => do
  let pct := Lean.mkIdent (.mkStr3 "p" fld.getId.toString "val")
  `(theorem $thm :
    ∀ p x, $f p x ⦃ o => Option.map (fun x => x.val) o = ShareMath.StakePool.referralFee $pct x.val ⦄ := $pf)

set_option hygiene false in
/-- `calc_pool_tokens_{stake,sol}_{deposit,withdrawal}_fee(p, amt)` never panics and returns
`poolTokensFee` at the rate held in the named `Fee` field. -/
macro "refines_stake_pool_fee_wrapper" fld:ident thm:ident f:ident ":=" pf:term : command => do
  let num := Lean.mkIdent (.mkStr4 "p" fld.getId.toString "numerator" "val")
  let den := Lean.mkIdent (.mkStr4 "p" fld.getId.toString "denominator" "val")
  `(theorem $thm :
    ∀ p x, $f p x ⦃ o => Option.map (fun x => x.val) o =
      ShareMath.StakePool.poolTokensFee $num $den x.val ⦄ := $pf)

set_option hygiene false in
/-- `calc_epoch_fee_amount(p, reward)` never panics and returns `epochFeeAmount` at the epoch fee. -/
macro "refines_stake_pool_epoch_fee" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ p x, $f p x ⦃ o => Option.map (fun x => x.val) o =
      ShareMath.StakePool.epochFeeAmount p.total_lamports.val p.pool_token_supply.val
        p.epoch_fee.numerator.val p.epoch_fee.denominator.val x.val ⦄ := $pf)

set_option hygiene false in
/-- `get_lamports_per_pool_token(p)` never panics and returns `lamportsPerPoolToken`. -/
macro "refines_stake_pool_lamports_per_token" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ p, $f p ⦃ o => Option.map (fun x => x.val) o =
      ShareMath.StakePool.lamportsPerPoolToken p.total_lamports.val p.pool_token_supply.val ⦄ := $pf)

namespace ProveLib.StakePool

/-- The ceiling the Rust computes, `(a + d - 1) / d`, is `⌈a / d⌉` for `d > 0`. -/
theorem ceilDiv_eq (a d : Nat) (hd : 0 < d) : ShareMath.StakePool.ceilDiv a d = (a + d - 1) / d := by
  unfold ShareMath.StakePool.ceilDiv
  have h := Nat.div_add_mod a d
  have hr := Nat.mod_lt a hd
  have e : a + d - 1 = d * (a / d) + (a % d + d - 1) := by omega
  have k : (d * (a / d) + (a % d + d - 1)) / d = a / d + (a % d + d - 1) / d := Nat.mul_add_div hd _ _
  rw [e, k]
  congr 1
  split
  · exact (Nat.div_eq_of_lt (by omega)).symm
  · exact (Nat.div_eq_of_lt_le (k := 1) (by omega) (by omega)).symm

/-- `ceilDiv_eq` as an unconditional rewrite, so `simp` can use it before the `d = 0` case is split. -/
theorem ceilDiv_ite (a d : Nat) :
    ShareMath.StakePool.ceilDiv a d = if d = 0 then (if a = 0 then 0 else 1) else (a + d - 1) / d := by
  split
  · subst_vars; simp [ShareMath.StakePool.ceilDiv]
  · exact ceilDiv_eq a d (by omega)

/-! A `u64` (or `u8`) widened to `u128` times a `u64` widened to `u128` never overflows: the product is at
most `u64::MAX²`. Stated as rewrites of the equation a `split` leaves, like `ProveLib.AmmCp.mul_iff`. -/

theorem mul_u64_iff (x y : U64) (o : Option U128) :
    U128.checked_mul (UScalar.cast .U128 x) (UScalar.cast .U128 y) = o ↔
    match o with | some z => z.val = x.val * y.val ∧ z.val ≤ U64.max * U64.max | none => False := by
  have hb : x.val * y.val ≤ U64.max * U64.max := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  rw [ProveLib.AmmCp.mul_iff]
  simp only [U64.cast_U128_val_eq]
  cases o <;> scalar_tac

theorem mul_u64_u8_iff (x : U64) (y : U8) (o : Option U128) :
    U128.checked_mul (UScalar.cast .U128 x) (UScalar.cast .U128 y) = o ↔
    match o with | some z => z.val = x.val * y.val ∧ z.val ≤ U64.max * U64.max | none => False := by
  have hb : x.val * y.val ≤ U64.max * U64.max := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  rw [ProveLib.AmmCp.mul_iff]
  simp only [U64.cast_U128_val_eq, U8.cast_U128_val_eq]
  cases o <;> scalar_tac

/-! `u64` checked operations as arithmetic, for `get_lamports_per_pool_token`. -/

theorem add64_iff (x y : U64) (o : Option U64) : x.checked_add y = o ↔
    match o with | some z => x.val + y.val ≤ U64.max ∧ z.val = x.val + y.val | none => U64.max < x.val + y.val := by
  have := U64.checked_add_bv_spec x y
  cases h : x.checked_add y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem sub64_iff (x y : U64) (o : Option U64) : x.checked_sub y = o ↔
    match o with | some z => y.val ≤ x.val ∧ z.val = x.val - y.val | none => x.val < y.val := by
  have := U64.checked_sub_bv_spec x y
  cases h : x.checked_sub y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem div64_val (x y : U64) : Option.map (fun z => z.val) (x.checked_div y) =
    if y.val = 0 then none else some (x.val / y.val) := by
  have := U64.checked_div_bv_spec x y
  cases h : x.checked_div y <;> simp only [h] at this <;> split <;> simp_all

theorem div128_val (x y : U128) : Option.map (fun z => z.val) (x.checked_div y) =
    if y.val = 0 then none else some (x.val / y.val) := by
  have := U128.checked_div_bv_spec x y
  cases h : x.checked_div y <;> simp only [h] at this <;> split <;> simp_all

/-- A zero quotient, in the orientation the `Some(0)` branches leave. -/
theorem zero_eq_div (a b : Nat) : 0 = a / b ↔ b = 0 ∨ a < b := by
  rw [eq_comm, Nat.div_eq_zero_iff]

/-- Lets `scalar_tac` bound a quotient by its dividend (a zero quotient when the dividend is below the divisor). -/
@[scalar_tac a / b] theorem div_le_self (a b : Nat) : a / b ≤ a := Nat.div_le_self a b

end ProveLib.StakePool

syntax "prove_stake_pool" "[" ident,* "]" "[" ident,* "]" : tactic

/- Family script: the amm-cp script (unfold, split every `if` and `match` with each checked operation
turned into arithmetic, `step` through `try_from`, then `scalar_tac`), with rewrites for the widened `u64`
products that cannot overflow, the `u64` checked operations, and the ceiling identity.
`scalar_tac` runs last, so a failure reports the arithmetic goal of the broken clause. -/
open Lean in
macro_rules
  | `(tactic| prove_stake_pool [$defs,*] [$specs,*]) => do
    let lem (d : TSyntax `ident) : TSyntax ``Lean.Parser.Tactic.simpLemma :=
      ⟨mkNode ``Lean.Parser.Tactic.simpLemma #[mkNullNode, mkNullNode, d.raw]⟩
    let ds := defs.getElems.map lem
    let ss := specs.getElems.map lem
    `(tactic| (
      intros
      simp only [$ds,*, lift, bind_ok, Option.map_some, Option.map_none, ProveLib.StakePool.div64_val,
        ProveLib.StakePool.div128_val]
      iterate 24 all_goals (try (first | split | step) <;> try simp only [bind_ok, spec_ok, spec_fail,
        ProveLib.StakePool.mul_u64_iff, ProveLib.StakePool.mul_u64_u8_iff, ProveLib.StakePool.add64_iff,
        ProveLib.StakePool.sub64_iff, ProveLib.AmmCp.mul_iff, ProveLib.AmmCp.add_iff, ProveLib.AmmCp.sub_iff,
        ProveLib.AmmCp.div_iff, U64.cast_U128_val_eq, U8.cast_U128_val_eq, ProveLib.StakePool.div64_val,
        ProveLib.StakePool.div128_val, Option.map_some, Option.map_none] at *)
      all_goals (try simp only [UScalar.eq_equiv, UScalar.neq_to_neq_val, UScalar.lt_equiv] at *)
      all_goals (try simp only [U64.cast_U128_val_eq, U8.cast_U128_val_eq, UScalar.ofNatCore_val_eq, UScalar.ofNat] at *)
      all_goals (try simp only [Option.map_some, Option.map_none, $ss,*, ProveLib.StakePool.ceilDiv_ite] at *)
      all_goals (try simp only [gt_iff_lt] at *)
      all_goals (try split_ifs)
      all_goals (try simp only [*, ↓reduceIte, Option.some.injEq, reduceCtorEq, ProveLib.StakePool.zero_eq_div])
      all_goals scalar_tac))
