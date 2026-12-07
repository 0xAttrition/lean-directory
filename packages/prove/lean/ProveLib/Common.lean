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

/-! ## Loops with a fixed number of iterations

Aeneas translates `for i in a..b` to `loop body (iter, state)`. When the range bounds are known
(`0..4`, `0..NUM_WORDS`), the script unrolls it one iteration at a time: each step rewrites `loop`
once and decides from the bounds whether the iterator yields or stops. Facts about the state carry
from one iteration to the next, so no loop invariant is needed. A loop whose bound is not known stops
the unrolling, and the proof fails where it stands. -/

/-- `a.cmp(&b)` on integers is a pure `compare`; this lets the script reach the `match` on its result. -/
theorem lift_compare {α} [Ord α] (a b : α) : lift (compare a b) = ok (compare a b) := rfl

theorem loop_unroll {α β} (body : α → Result (ControlFlow α β)) (x : α) :
    loop body x = (do let r ← body x; match r with | .cont x' => loop body x' | .done y => ok y) := by
  conv_lhs => rw [loop]
  rfl

theorem range_next_some {β} (range : core.ops.range.Range Usize)
    (k : Option Usize × core.ops.range.Range Usize → Result β) (Q : β → Prop)
    (h : range.start.val < range.end.val)
    (hk : ∀ r' : core.ops.range.Range Usize, r'.start.val = range.start.val + 1 → r'.end = range.end →
      k (some range.start, r') ⦃ Q ⦄) :
    (core.iter.range.IteratorRange.next core.iter.range.StepUsize range >>= k) ⦃ Q ⦄ := by
  apply spec_bind (core.iter.range.IteratorRange.next_Usize_some_spec range h)
  rintro ⟨o, r'⟩ ⟨h1, h2, h3⟩
  subst h1
  exact hk r' h2 h3

theorem range_next_none {β} (range : core.ops.range.Range Usize)
    (k : Option Usize × core.ops.range.Range Usize → Result β) (Q : β → Prop)
    (h : range.start.val ≥ range.end.val) (hk : k (none, range) ⦃ Q ⦄) :
    (core.iter.range.IteratorRange.next core.iter.range.StepUsize range >>= k) ⦃ Q ⦄ := by
  apply spec_bind (core.iter.range.IteratorRange.next_Usize_none_spec range h)
  rintro ⟨o, r'⟩ ⟨h1, h2⟩
  subst h1 h2
  exact hk

/-- `(a..b).rev()`: yields `b - 1` and shrinks the end. -/
theorem rev_range_next_some {β} (r : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (k : Option Usize × core.iter.adapters.rev.Rev (core.ops.range.Range Usize) → Result β) (Q : β → Prop)
    (h : r.iter.start.val < r.iter.end.val)
    (hk : ∀ e : Usize, e.val = r.iter.end.val - 1 →
      k (some e, ⟨{ start := r.iter.start, «end» := e }⟩) ⦃ Q ⦄) :
    (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) r >>= k) ⦃ Q ⦄ := by
  simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.backward_checked, core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt, h, decide_true, ↓reduceIte, bind_ok, Aeneas.Std.bind_assoc]
  rw [dite_cond_eq_true (by simp only [eq_iff_iff, iff_true]; scalar_tac)]
  simp only [bind_ok]
  show Std.bind (ok (some (UScalar.ofNatCore (r.iter.end.val - (1#usize).val) (by scalar_tac)),
    ⟨{ start := r.iter.start, «end» := UScalar.ofNatCore (r.iter.end.val - (1#usize).val) (by scalar_tac) }⟩)) k ⦃ Q ⦄
  rw [bind_ok]
  exact hk _ (by simp [UScalar.ofNatCore_val_eq])

theorem rev_range_next_none {β} (r : core.iter.adapters.rev.Rev (core.ops.range.Range Usize))
    (k : Option Usize × core.iter.adapters.rev.Rev (core.ops.range.Range Usize) → Result β) (Q : β → Prop)
    (h : r.iter.start.val ≥ r.iter.end.val) (hk : k (none, r) ⦃ Q ⦄) :
    (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) r >>= k) ⦃ Q ⦄ := by
  simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back, core.iter.range.UScalarStep,
    core.cmp.PartialOrdUsize, core.cmp.impls.PartialOrdUsize.lt,
    show ¬ (r.iter.start.val < r.iter.end.val) from by omega, decide_false, Bool.false_eq_true, ↓reduceIte, bind_ok]
  cases r
  rename_i it
  show Std.bind (ok (none, ⟨it⟩)) k ⦃ Q ⦄
  rw [bind_ok]
  exact hk

end ProveLib

/-! ## Bit masks, shifts and rounding up

Facts `scalar_tac` cannot derive itself. They sit behind `open ProveLib.Extra in scalar_tac`, the
script's last finishing attempt, because the product fact adds a case split for every product. -/
namespace ProveLib.Extra

@[scoped scalar_tac x &&& y]
theorem and_le_right (x y : Nat) : x &&& y ≤ y := Nat.and_le_right

@[scoped scalar_tac x >>> n]
theorem shiftRight_eq_div (x n : Nat) : x >>> n = x / 2 ^ n := Nat.shiftRight_eq_div_pow x n

/-- `x / y + 1` (rounding up when there is a remainder) never passes `x`. -/
@[scoped scalar_tac x % y]
theorem mod_pos_div_lt (x y : Nat) : x % y = 0 ∨ x / y < x := by
  rcases Nat.eq_zero_or_pos (x % y) with h | h
  · exact Or.inl h
  · right
    match y, h with
    | 0, h => simpa using h
    | 1, h => omega
    | y + 2, h => exact Nat.div_lt_self (Nat.pos_of_ne_zero (fun hx => by simp [hx] at h)) (by omega)

/-- Two 64-bit halves multiply into 128 bits (the `lo * hi` steps of wide multiplication). -/
@[scoped scalar_tac x * y]
theorem mul_le_of_lt_pow64 (x y : Nat) : 2 ^ 64 ≤ x ∨ 2 ^ 64 ≤ y ∨ x * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) := by
  by_cases hx : 2 ^ 64 ≤ x
  · exact Or.inl hx
  by_cases hy : 2 ^ 64 ≤ y
  · exact Or.inr (Or.inl hy)
  exact Or.inr (Or.inr (Nat.mul_le_mul (by omega) (by omega)))

end ProveLib.Extra

/-- One iteration of a loop whose range bounds are known (see `ProveLib.loop_unroll`). Fails, changing
nothing, when the goal is not a loop or its bound cannot be decided. -/
macro "prove_loop_step" : tactic => `(tactic| (
  rw [ProveLib.loop_unroll]
  simp only [Aeneas.Std.bind_assoc]
  first
    | (apply ProveLib.range_next_some (h := by scalar_tac); intro _ _ _; try simp only at *)
    | apply ProveLib.range_next_none (h := by scalar_tac)
    | (apply ProveLib.rev_range_next_some (h := by scalar_tac); intro _ _; try simp only at *)
    | apply ProveLib.rev_range_next_none (h := by scalar_tac)
  try simp only []
  step*))

open Lean Meta Elab Tactic in
/-- Splits the most recent pair-typed local (`x : A × B` from a call returning a pair) into its parts. -/
elab "prove_cases_pair" : tactic => liftMetaTactic fun g => g.withContext do
  for d in (← getLCtx).decls.toArray.reverse do
    let some d := d | continue
    if d.isImplementationDetail then continue
    if (← whnfR (← instantiateMVars d.type)).isAppOfArity ``Prod 2 then
      return (← g.cases d.fvarId).toList.map (·.mvarId)
  throwError "no pair to split"

/-- Moves `step*` past two things it stops at: a pure value lifted into the monad (`lift (compare a b)`),
and a pair result destructured by `let (a, b) := x`. Fails, changing nothing, when neither is there. -/
macro "prove_unstick" : tactic => `(tactic| first
  | (simp only [ProveLib.lift_compare, bind_tc_ok]; try step*)
  | (prove_cases_pair; (try simp only at *); try step*))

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
      all_goals (repeat' (first | prove_loop_step | (split <;> try step*) | prove_unstick))
      all_goals (try step*)
      iterate 2 all_goals (try (split <;> try step*))
      all_goals (try simp_all [$ss,*])
      all_goals (try split_ifs)
      all_goals (try simp_all [$ss,*])
      all_goals (intros; first | (apply decide_eq_false; scalar_tac) | scalar_tac | (open ProveLib.Extra in scalar_tac))))

/-! ## Reusing callee proofs

A no-panic run first tries a `prove_helper` lemma for each crate function the target calls, callees
first. A proven lemma is a `@[step]` spec, so callers step over that call instead of unfolding it;
a lemma that does not prove is dropped without a trace, so it can never fail the build. The target's
proof (`prove_refines_np`) then unfolds only the functions that got no lemma, and falls back to
unfolding everything when that does not close. Every lemma it uses is a kernel-checked theorem
whose axioms the audit counts with the target's. -/

open Lean Elab Command in
elab "prove_helper " id:ident " : " t:term " := " "by " tac:tacticSeq : command => do
  let saved ← get
  let errors (s : Command.State) := (s.messages.toList.filter (·.severity == .error)).length
  elabCommand (← `(command|
    set_option Elab.async false in set_option maxHeartbeats 400000 in set_option linter.all false in
    @[step] theorem $id : $t := by $tac))
  let declName := (← getCurrNamespace) ++ id.getId
  -- A lemma that elaborated with an error, or closed with `sorry`, is dropped (REVIEW-053 F1).
  let sorried ← if (← get).env.contains declName then
      pure ((← liftCoreM (collectAxioms declName)).contains ``sorryAx) else pure false
  if errors (← get) > errors saved || sorried then set saved
  else logInfo m!"prove_helper: {id.getId} proven"

/-- `prove_refines_np [defs] [helpers]`: `helpers[i]` names the `prove_helper` lemma for `defs[i]`. -/
syntax "prove_refines_np" "[" ident,* "]" "[" ident,* "]" : tactic

open Lean Elab Tactic in
elab_rules : tactic
  | `(tactic| prove_refines_np [$defs,*] [$helpers,*]) => do
    let env ← getEnv
    let ns ← getCurrNamespace
    let keep := (defs.getElems.zip helpers.getElems).filter (fun (_, h) => !env.contains (ns ++ h.getId)) |>.map (·.1)
    if keep.size == defs.getElems.size then
      evalTactic (← `(tactic| prove_refines [$defs,*] []))
    else
      -- A heartbeat timeout is a runtime exception `first` does not catch; the fallback also gets a fresh budget (REVIEW-053 N2).
      let s ← saveState
      tryCatchRuntimeEx (withCurrHeartbeats (evalTactic (← `(tactic| prove_refines [$keep,*] [])))) fun _ => do
        s.restore (restoreInfo := true)
        withCurrHeartbeats (evalTactic (← `(tactic| prove_refines [$defs,*] [])))
