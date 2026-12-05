/- Width-generic checked arithmetic for spec families, as `iff` rewrites of Aeneas's generic specs
(`core.num.checked_*_UScalar_bv_spec`), and the `prove_checked` family script built on them.
No attributes: importing this file changes no `simp` or `scalar_tac` set. Imported by `ProveLib.StakePool` only.
Already in Aeneas and not restated: `UScalar.wrapping_{add,sub,mul}_val_eq`, `IScalar.wrapping_{add,sub,mul}_val_eq`,
`UScalar.cast_val_mod_pow_greater_numBits_eq` (widening casts), `UScalar.cast_val_eq` (truncating casts). -/
import Aeneas
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace ProveLib.Arith

/-! Each unsigned checked operation as arithmetic, for every width. Stated as a rewrite of the equation a
`split` leaves, so `simp` matches it syntactically. -/

theorem checked_add_iff {ty} (x y : UScalar ty) (o : Option (UScalar ty)) : core.num.checked_add_UScalar x y = o ↔
    match o with | some z => x.val + y.val ≤ UScalar.max ty ∧ z.val = x.val + y.val | none => UScalar.max ty < x.val + y.val := by
  have := core.num.checked_add_UScalar_bv_spec x y
  cases h : core.num.checked_add_UScalar x y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem checked_sub_iff {ty} (x y : UScalar ty) (o : Option (UScalar ty)) : core.num.checked_sub_UScalar x y = o ↔
    match o with | some z => y.val ≤ x.val ∧ z.val = x.val - y.val | none => x.val < y.val := by
  have := core.num.checked_sub_UScalar_bv_spec x y
  cases h : core.num.checked_sub_UScalar x y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem checked_mul_iff {ty} (x y : UScalar ty) (o : Option (UScalar ty)) : core.num.checked_mul_UScalar x y = o ↔
    match o with | some z => x.val * y.val ≤ UScalar.max ty ∧ z.val = x.val * y.val | none => UScalar.max ty < x.val * y.val := by
  have := core.num.checked_mul_UScalar_bv_spec x y
  cases h : core.num.checked_mul_UScalar x y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem checked_div_iff {ty} (x y : UScalar ty) (o : Option (UScalar ty)) : core.num.checked_div_UScalar x y = o ↔
    match o with | some z => 0 < y.val ∧ z.val = x.val / y.val | none => y.val = 0 := by
  have := core.num.checked_div_UScalar_bv_spec x y
  cases h : core.num.checked_div_UScalar x y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

theorem checked_rem_iff {ty} (x y : UScalar ty) (o : Option (UScalar ty)) : core.num.checked_rem_UScalar x y = o ↔
    match o with | some z => 0 < y.val ∧ z.val = x.val % y.val | none => y.val = 0 := by
  have := core.num.checked_rem_UScalar_bv_spec x y
  cases h : core.num.checked_rem_UScalar x y <;> cases o <;> simp only [h] at this <;>
    simp only [reduceCtorEq, false_iff, Option.some.injEq] <;> scalar_tac

/-- A checked division returned as the function's result. -/
theorem checked_div_val {ty} (x y : UScalar ty) : Option.map (fun z => z.val) (core.num.checked_div_UScalar x y) =
    if y.val = 0 then none else some (x.val / y.val) := by
  have := core.num.checked_div_UScalar_bv_spec x y
  cases h : core.num.checked_div_UScalar x y <;> simp only [h] at this <;> split <;> simp_all

/-- Two values widened to a type with at least their summed bit widths multiply without overflow; the
product bound is what lets `scalar_tac` (linear) rule out overflow in a later checked step. -/
theorem checked_mul_cast_iff {s t ty : UScalarTy} (x : UScalar s) (y : UScalar t) (o : Option (UScalar ty))
    (h : s.numBits + t.numBits ≤ ty.numBits) :
    core.num.checked_mul_UScalar (UScalar.cast ty x) (UScalar.cast ty y) = o ↔
    match o with | some z => z.val = x.val * y.val ∧ z.val ≤ UScalar.max s * UScalar.max t | none => False := by
  have hb : x.val * y.val ≤ UScalar.max s * UScalar.max t := Nat.mul_le_mul (by scalar_tac) (by scalar_tac)
  have hm : x.val * y.val ≤ UScalar.max ty := by
    have := Nat.mul_lt_mul'' x.hBounds y.hBounds
    rw [← Nat.pow_add] at this
    have := Nat.pow_le_pow_right (n := 2) (by omega) h
    rw [UScalar.max_def]; omega
  rw [checked_mul_iff, UScalar.cast_val_mod_pow_greater_numBits_eq ty x (by omega),
    UScalar.cast_val_mod_pow_greater_numBits_eq ty y (by omega)]
  cases o <;> simp only [hm, true_and, iff_false, Nat.not_lt]
  exact ⟨fun h => ⟨h, h ▸ hb⟩, fun h => h.1⟩

/-- A zero quotient, in the orientation the `Some(0)` branches leave. -/
theorem zero_eq_div (a b : Nat) : 0 = a / b ↔ b = 0 ∨ a < b := by
  rw [eq_comm, Nat.div_eq_zero_iff]

end ProveLib.Arith

/-- Family script for functions built from checked unsigned operations: unfold `defs`, split every `if` and
`match` with each checked result turned into arithmetic, `step` through the rest, unfold `specs` (spec
definitions and any family rewrites), then close with `scalar_tac`, so a failure reports the arithmetic
goal of the broken clause. Used by `prove_stake_pool` only so far. -/
syntax "prove_checked" "[" ident,* "]" "[" ident,* "]" : tactic

open Lean in
macro_rules
  | `(tactic| prove_checked [$defs,*] [$specs,*]) => do
    let lem (d : Syntax) : TSyntax ``Lean.Parser.Tactic.simpLemma :=
      ⟨mkNode ``Lean.Parser.Tactic.simpLemma #[mkNullNode, mkNullNode, d]⟩
    let ds := defs.getElems.map (lem ·.raw)
    let ss := specs.getElems.map (lem ·.raw)
    let std (a b : String) := lem (mkIdent (.mkStr4 "Aeneas" "Std" a b))
    let widths := ["U8", "U16", "U32", "U64", "U128", "Usize"]
    -- The per-width wrappers (`U64.checked_add`, ...) unfold to the generic operations the lemmas name.
    let ops := (widths.flatMap fun w => ["add", "sub", "mul", "div", "rem"].map (std w s!"checked_{·}")).toArray
    -- Bit widths and maxima as literals, so a widening side condition reduces to `64 ≤ 128`.
    let bits := (widths.map fun w => std "UScalarTy" s!"{w}_numBits_eq").toArray ++
      (widths.dropLast.map fun w => std "UScalar" s!"max_UScalarTy_{w}_eq").toArray
    `(tactic| (
      intros
      simp only [$ds,*, $ops,*, lift, bind_ok, Option.map_some, Option.map_none, ProveLib.Arith.checked_div_val]
      iterate 24 all_goals (try (first | split | step) <;>
        (try simp only [ProveLib.Arith.checked_mul_cast_iff, $bits,*] at *) <;> try simp only [bind_ok, spec_ok,
          spec_fail, ProveLib.Arith.checked_add_iff, ProveLib.Arith.checked_sub_iff, ProveLib.Arith.checked_mul_iff,
          ProveLib.Arith.checked_div_iff, ProveLib.Arith.checked_rem_iff, ProveLib.Arith.checked_div_val,
          UScalar.cast_val_mod_pow_greater_numBits_eq, $bits,*, Option.map_some, Option.map_none] at *)
      all_goals (try simp only [UScalar.eq_equiv, UScalar.neq_to_neq_val, UScalar.lt_equiv] at *)
      all_goals (try simp only [UScalar.cast_val_mod_pow_greater_numBits_eq, $bits,*, UScalar.ofNatCore_val_eq,
        UScalar.ofNat] at *)
      all_goals (try simp only [Option.map_some, Option.map_none, $ss,*] at *)
      all_goals (try simp only [gt_iff_lt] at *)
      all_goals (try split_ifs)
      all_goals (try simp only [*, ↓reduceIte, Option.some.injEq, reduceCtorEq, ProveLib.Arith.zero_eq_div])
      all_goals scalar_tac))
