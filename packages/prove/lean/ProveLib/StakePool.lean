/- Spec family `stake-pool`: SPL Stake Pool's pool-token maths (`program/src/state.rs` at
`26ca9dd11d4d562703b52383cd18881b37454e69`) against `ShareMath.StakePool`.
Rust shape (upstream signatures): `Fee { denominator: u64, numerator: u64 }` with
`Fee::apply(&self, amt: u64) -> Option<u128>`, and `StakePool` methods taking `&self` and a `u64`
(none for `get_lamports_per_pool_token`) and returning `Option<u64>`.
Each statement says the function never panics and gives its exact `Option` result for every input. -/
import ProveLib.Common
import ProveLib.Arithmetic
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

/-- Lets `scalar_tac` bound a quotient by its dividend (a zero quotient when the dividend is below the divisor). -/
@[scalar_tac a / b] theorem div_le_self (a b : Nat) : a / b ≤ a := Nat.div_le_self a b

end ProveLib.StakePool

syntax "prove_stake_pool" "[" ident,* "]" "[" ident,* "]" : tactic

/- Family script: `prove_checked` (ProveLib.Arithmetic) with the ceiling identity as an extra rewrite. -/
macro_rules
  | `(tactic| prove_stake_pool [$defs,*] [$specs,*]) =>
    `(tactic| prove_checked [$defs,*] [$specs,*, ProveLib.StakePool.ceilDiv_ite])
