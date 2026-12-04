/- Generic lemmas and the shared refinement tactic used by every spec family. -/
import Aeneas
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace ProveLib

theorem array_eq_eq_slice_eq {T : Type} {N : Usize} (p : core.cmp.PartialEq T T) (a b : Array T N) :
    core.array.equality.PartialEqArray.eq p a b = core.slice.cmp.PartialEqSlice.eq p a.to_slice b.to_slice := by
  simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq, Array.to_slice, Slice.from_val,
    Slice.length, Array.length]

/-- Aeneas has a `step` spec for slice equality but not for `[u8; N]` `==`. -/
@[step]
theorem array_u8_eq_spec {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.eq core.cmp.PartialEqU8 a b ⦃ r => r ↔ a = b ⦄ := by
  rw [array_eq_eq_slice_eq]
  apply spec_mono (core.slice.cmp.PartialEqSlice.eq_homo_spec _ _ _ (by intro x y; simp [liftFun2]))
  intro r hr
  rw [hr]
  constructor
  · intro h
    have hv : a.val = b.val := by simpa [Array.val_to_slice] using congrArg Slice.val h
    exact Aeneas.Std.Array.ext a b hv
  · intro h; rw [h]

@[step]
theorem array_u8_ne_spec {N : Usize} (a b : Array U8 N) :
    core.array.equality.PartialEqArray.ne core.cmp.PartialEqU8 a b ⦃ r => r ↔ a ≠ b ⦄ := by
  unfold core.array.equality.PartialEqArray.ne
  apply spec_bind (array_u8_eq_spec a b)
  intro r hr
  simp only [spec_ok]
  cases r <;> simp_all

/-- `uN::try_from(x)` (modelled by `core.num.tryFromUScalar`): `Ok` with the same value when it fits,
`Err` otherwise. Keeps the `% 2^N` of a raw cast out of proofs. -/
@[step]
theorem tryFromUScalar_spec {src : UScalarTy} (tgt : UScalarTy) (i : UScalar src) :
    core.num.tryFromUScalar tgt i
    ⦃ (r : core.result.Result (UScalar tgt) core.num.error.TryFromIntError) =>
      match r with
      | .Ok x => x.val = i.val ∧ i.val ≤ UScalar.max tgt
      | .Err _ => UScalar.max tgt < i.val ⦄ := by
  unfold core.num.tryFromUScalar
  split <;> rename_i hb <;> simp only [WP.spec_ok]
  · have hcast := UScalar.cast_inBounds_spec (src_ty := src) (tgt_ty := tgt) i (by omega)
    simp only [lift, WP.spec_ok] at hcast
    exact ⟨hcast, by omega⟩
  · omega

-- `u64::MAX - x` leaves a `x ≤ U64.rMax` side condition; let scalar_tac read the literal.
attribute [scalar_tac_simps] U8.rMax U16.rMax U32.rMax U64.rMax U128.rMax

/-- `a * b / c ≤ a` when `b ≤ c`: a floor share of a whole never exceeds the whole. -/
theorem mul_div_le_left (a b c : Nat) (h : b ≤ c) : a * b / c ≤ a := by
  rcases Nat.eq_zero_or_pos c with hc | hc
  · subst hc; simp
  · exact Nat.div_le_of_le_mul (by rw [Nat.mul_comm c a]; exact Nat.mul_le_mul_left a h)

end ProveLib

/-- The shared refinement script. `defs` are the user's function and the crate helpers it calls
(the bridge generator lists them); `specs` are the spec definitions to unfold. The same text runs for
every function of a family; a failing run leaves the goal of the spec clause the code breaks. -/
syntax "prove_refines" "[" ident,* "]" "[" ident,* "]" : tactic

open Lean in
macro_rules
  | `(tactic| prove_refines [$defs,*] [$specs,*]) => do
    let lem (d : TSyntax `ident) : TSyntax ``Lean.Parser.Tactic.simpLemma :=
      ⟨mkNode ``Lean.Parser.Tactic.simpLemma #[mkNullNode, mkNullNode, d.raw]⟩
    let ds := defs.getElems.map lem
    let ss := specs.getElems.map lem
    `(tactic| (
      intros
      simp only [$ds,*, core.option.Option.ok_or, global_simps]
      step*
      iterate 6 all_goals (try (split <;> try step*))
      all_goals (try step*)
      iterate 2 all_goals (try (split <;> try step*))
      all_goals (try simp_all [$ss,*])
      all_goals (try split_ifs)
      all_goals (try simp_all [$ss,*])
      all_goals (intros; first | (apply decide_eq_false; scalar_tac) | scalar_tac)))
