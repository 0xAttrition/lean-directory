/- Spec family `amm-cp`: the curve helpers of Raydium CP-Swap against `AmmMath.ConstantProduct`.
Rust shape (upstream signatures, `u128` arguments):
* `Fees::trading_fee(amount: u128, trade_fee_rate: u64) -> Option<u128>`
* `ConstantProductCurve::swap_base_input_without_fees(input, input_vault, output_vault: u128) -> u128`
* `ConstantProductCurve::lp_tokens_to_trading_tokens(lp, supply, vault_0, vault_1: u128, RoundDirection)
  -> Option<TradingTokenResult>`
Each statement says the function never panics (inside the stated precondition where it can) and gives its
exact `Some`/`None` behaviour. -/
import ProveLib.Common
import AmmMath.ConstantProduct
open Aeneas Aeneas.Std Aeneas.Std.WP Result

set_option hygiene false in
/-- `trading_fee(amount, rate)` refines `AmmMath.ConstantProduct.tradeFee`: never panics, returns
`Some fee` exactly when `amount * rate + 1_000_000` fits in `u128` (every checked step succeeds), with
`fee = ceil(amount * rate / 1_000_000)`, and `None` otherwise. -/
macro "refines_amm_cp_trading_fee" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ amount rate, $f amount rate ⦃ o => match o with
      | some fee => amount.val * rate.val + AmmMath.ConstantProduct.FEE_DENOM ≤ U128.max ∧
          fee.val = AmmMath.ConstantProduct.tradeFee amount.val rate.val
      | none => U128.max < amount.val * rate.val + AmmMath.ConstantProduct.FEE_DENOM ⦄ := $pf)

set_option hygiene false in
/-- `swap_base_input_without_fees(input, x, y)` refines `AmmMath.ConstantProduct.swapOut x y input 0`
(`floor(input * y / (x + input))`) and does not panic, for every input where `input * y` and `x + input`
fit in `u128` and `x + input > 0`. Outside this domain the function is not covered by this proof. -/
macro "refines_amm_cp_swap_base_input" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ input x y, input.val * y.val ≤ U128.max → x.val + input.val ≤ U128.max → 0 < x.val + input.val →
      $f input x y ⦃ out => out.val = AmmMath.ConstantProduct.swapOut x.val y.val input.val 0 ⦄ := $pf)

set_option hygiene false in
/-- `lp_tokens_to_trading_tokens(lp, supply, v0, v1, dir)` refines `lpToTokensFloor` (for `Floor`) and
`lpToTokensCeil` (for `Ceiling`) on both vaults: never panics (the ceiling increment stays inside `u128`),
returns `Some` exactly when `lp * v0` and `lp * v1` fit in `u128` and `supply > 0`, and `None` otherwise. -/
macro "refines_amm_cp_lp_to_tokens" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ lp supply v0 v1 dir, $f lp supply v0 v1 dir ⦃ o => match o with
      | some r => lp.val * v0.val ≤ U128.max ∧ lp.val * v1.val ≤ U128.max ∧ 0 < supply.val ∧
          (match dir with
            | .Floor => r.token_0_amount.val = AmmMath.ConstantProduct.lpToTokensFloor lp.val supply.val v0.val ∧
                r.token_1_amount.val = AmmMath.ConstantProduct.lpToTokensFloor lp.val supply.val v1.val
            | .Ceiling => r.token_0_amount.val = AmmMath.ConstantProduct.lpToTokensCeil lp.val supply.val v0.val ∧
                r.token_1_amount.val = AmmMath.ConstantProduct.lpToTokensCeil lp.val supply.val v1.val)
      | none => U128.max < lp.val * v0.val ∨ U128.max < lp.val * v1.val ∨ supply.val = 0 ⦄ := $pf)

namespace ProveLib.AmmCp

/-- With a zero fee rate the curve input is the whole input, so `swapOut x y n 0 = n * y / (x + n)`:
the `amm-cp.swap-base-input` result is the `swapOut` the AmmMath swap theorems talk about. -/
theorem swapOut_zero_fee (x y n : Nat) : AmmMath.ConstantProduct.swapOut x y n 0 = n * y / (x + n) := by
  simp [AmmMath.ConstantProduct.swapOut, AmmMath.ConstantProduct.amountInLessFee,
    AmmMath.ConstantProduct.tradeFee, AmmMath.ConstantProduct.ceilDiv, AmmMath.ConstantProduct.FEE_DENOM]

/-- The ceiling increment cannot overflow: with `lp * v ≤ M` and `s > 0`, a non-zero remainder means
`lp * v / s < M`. (Without `lp * v ≤ M` it is false: `lp = M, v = 3, s = 2`.) -/
theorem div_lt_max_of_rem (p s M : Nat) (hp : p ≤ M) (hs : 0 < s) (hr : 0 < p % s) : p / s < M := by
  have hs2 : 1 < s := by
    rcases Nat.lt_or_ge 1 s with h | h
    · exact h
    · have : s = 1 := by omega
      subst this; rw [Nat.mod_one] at hr; omega
  have hp0 : 0 < p := by
    rcases Nat.eq_zero_or_pos p with h | h
    · subst h; rw [Nat.zero_mod] at hr; omega
    · exact h
  have := Nat.div_lt_self hp0 hs2
  omega

/-! Each checked `u128` operation as arithmetic, stated as a rewrite of the equation a `split` leaves so
`simp` matches it syntactically. (Elaborating a lemma against the wrong hypothesis instead unfolds 128-bit
literals until Lean's recursion limit.) Public only because the family script in `Bridge` names them. -/

theorem mul_iff (x y : U128) (o : Option U128) : x.checked_mul y = o ↔
    match o with | some z => x.val * y.val ≤ U128.max ∧ z.val = x.val * y.val | none => U128.max < x.val * y.val := by
  have := U128.checked_mul_bv_spec x y
  cases h : x.checked_mul y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem add_iff (x y : U128) (o : Option U128) : x.checked_add y = o ↔
    match o with | some z => x.val + y.val ≤ U128.max ∧ z.val = x.val + y.val | none => U128.max < x.val + y.val := by
  have := U128.checked_add_bv_spec x y
  cases h : x.checked_add y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem sub_iff (x y : U128) (o : Option U128) : x.checked_sub y = o ↔
    match o with | some z => y.val ≤ x.val ∧ z.val = x.val - y.val | none => x.val < y.val := by
  have := U128.checked_sub_bv_spec x y
  cases h : x.checked_sub y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem rem_iff (x y : U128) (o : Option U128) : x.checked_rem y = o ↔
    match o with | some z => 0 < y.val ∧ z.val = x.val % y.val | none => y.val = 0 := by
  have := U128.checked_rem_bv_spec x y
  cases h : x.checked_rem y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

/-- Division, with the ceiling-increment bound: a non-zero remainder keeps the quotient below `u128::MAX`. -/
theorem div_iff (x y : U128) (o : Option U128) : x.checked_div y = o ↔
    match o with
    | some z => 0 < y.val ∧ z.val = x.val / y.val ∧ (0 < x.val % y.val → z.val < U128.max)
    | none => y.val = 0 := by
  have := U128.checked_div_bv_spec x y
  have hb : ∀ z : U128, 0 < y.val → z.val = x.val / y.val → 0 < x.val % y.val → z.val < U128.max := by
    intro z hy hz hr; rw [hz]; exact div_lt_max_of_rem x.val y.val U128.max (by scalar_tac) hy hr
  cases h : x.checked_div y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;>
    first
    | scalar_tac
    | (constructor <;> intro hh <;>
        first | (subst hh; exact ⟨by omega, this.2.1, hb _ (by omega) this.2.1⟩) | (apply UScalar.val_eq_imp; omega))

end ProveLib.AmmCp

syntax "prove_amm_cp" "[" ident,* "]" "[" ident,* "]" : tactic

/- Family script: unfold the function, split every `if` and `match` (each checked-operation result becomes
arithmetic through the lemmas above), `step` through the ceiling `+ 1`, then close with `scalar_tac`.
`scalar_tac` runs last, so a failure reports the arithmetic goal of the broken clause. -/
open Lean in
macro_rules
  | `(tactic| prove_amm_cp [$defs,*] [$specs,*]) => do
    let lem (d : TSyntax `ident) : TSyntax ``Lean.Parser.Tactic.simpLemma :=
      ⟨mkNode ``Lean.Parser.Tactic.simpLemma #[mkNullNode, mkNullNode, d.raw]⟩
    let ds := defs.getElems.map lem
    let ss := specs.getElems.map lem
    `(tactic| (
      intros
      simp only [$ds,*, lift, core.convert.FromSame.from, bind_ok, core.option.Option.unwrap, Result.ofOption]
      iterate 24 all_goals (try (first | split | step) <;> try simp only [bind_ok, spec_ok, spec_fail,
        ProveLib.AmmCp.mul_iff, ProveLib.AmmCp.add_iff, ProveLib.AmmCp.sub_iff, ProveLib.AmmCp.div_iff,
        ProveLib.AmmCp.rem_iff] at *)
      all_goals (try simp only [UScalar.eq_equiv, UScalar.neq_to_neq_val] at *)
      all_goals (try simp only [ProveLib.AmmCp.swapOut_zero_fee] at *)
      all_goals (try simp only [core.convert.num.FromU128U64.from_val_eq, $ss,*] at *)
      all_goals (try simp_all only [gt_iff_lt])
      all_goals (try split_ifs)
      all_goals scalar_tac))
