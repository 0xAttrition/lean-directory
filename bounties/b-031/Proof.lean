import OrcaWhirlpoolMath
open Aeneas Aeneas.Std Aeneas.Std.WP Result orca_whirlpool_math

-- Loop unrolling lemmas adapted from lean-directory packages/prove (MIT, LeanSVM)
namespace ProveLib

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
      k (some e, ⟨⟨r.iter.start, e⟩⟩) ⦃ Q ⦄) :
    (core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next
      (core.ops.range.Range.Insts.DoubleEndedIterator core.iter.range.StepUsize) r >>= k) ⦃ Q ⦄ := by
  simp only [core.iter.adapters.rev.Rev.Insts.CoreIterTraitsIteratorIterator.next,
    core.ops.range.Range.Insts.CoreIterTraitsDoubleEndedIterator.next_back,
    core.iter.range.UScalarStep, core.iter.range.UScalarStep.backward_checked, core.cmp.PartialOrdUsize,
    core.cmp.impls.PartialOrdUsize.lt, h, decide_true, ↓reduceIte, bind_ok, Aeneas.Std.bind_assoc]
  rw [dite_eq_left_of_eq_true (by simp only [eq_iff_iff, iff_true]; scalar_tac)]
  simp only [bind_ok]
  show Std.bind (ok (some (UScalar.ofNatCore (r.iter.end.val - (1#usize).val) (by scalar_tac)),
    ⟨⟨r.iter.start, UScalar.ofNatCore (r.iter.end.val - (1#usize).val) (by scalar_tac)⟩⟩)) k ⦃ Q ⦄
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

namespace OrcaPrep


theorem lo_u128_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128 x ⦃ z => z.val = x.val % 2^64 ⦄ := by
  simp only [U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo_u128, math.u256_math.U64_MAX]
  step*
  rw [UScalar.val_and, UScalar.cast_val_eq]
  have : (core.num.U64.MAX).val = 2^64 - 1 := by rfl
  rw [this]; norm_num
  exact Nat.and_two_pow_sub_one_eq_mod _ 64

theorem hi_u128_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 x ⦃ z => z.val = x.val / 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi_u128 math.u256_math.U64_RESOLUTION
  step*

theorem lo_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo x ⦃ z => z.val = x.val % 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.lo math.u256_math.U64_MAX
  step*
  rw [UScalar.cast_val_eq, i1_post, UScalar.val_and, UScalar.cast_val_eq]
  have : (core.num.U64.MAX).val = 2^64 - 1 := by rfl
  rw [this, show (2^64-1) % 2^UScalarTy.U128.numBits = 2^64-1 from rfl,
    Nat.and_two_pow_sub_one_eq_mod, show UScalarTy.U64.numBits = 64 from rfl, Nat.mod_mod]

theorem hi_spec (x : Std.U128) :
    U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi x ⦃ z => z.val = x.val / 2^64 ⦄ := by
  unfold U128.Insts.Orca_whirlpool_mathMathU256_mathLoHi.hi math.u256_math.U64_RESOLUTION
  step*

theorem hi_lo_spec (h l : Std.U64) :
    math.u256_math.hi_lo h l ⦃ z => z.val = h.val * 2^64 + l.val ⦄ := by
  unfold math.u256_math.hi_lo math.u256_math.U64_RESOLUTION
  step*
  have hl := l.hBounds; have hh := h.hBounds
  simp only [UScalarTy.numBits] at hl hh
  have e1 : i1.val = h.val * 2^64 := by
    rw [i1_post, i_post, UScalar.cast_val_eq, Nat.shiftLeft_eq]
    simp only [U128.size, U128.numBits, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have e2 : i2.val = l.val := by
    rw [i2_post, UScalar.cast_val_eq]; simp only [UScalarTy.numBits]; omega
  rw [UScalar.val_or, e1, e2, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt (by omega)]

/-- value of a 4-word U256 -/
def w (u : math.u256_math.U256Muldiv) (i : Nat) : Nat := (u.items.val.getD i 0#u64).val
def V (u : math.u256_math.U256Muldiv) : Nat := w u 0 + w u 1 * 2^64 + w u 2 * 2^128 + w u 3 * 2^192

theorem new_spec (h l : Std.U128) :
    math.u256_math.U256Muldiv.new h l ⦃ u => V u = h.val * 2^128 + l.val ∧
      w u 0 = l.val % 2^64 ∧ w u 1 = l.val / 2^64 ∧ w u 2 = h.val % 2^64 ∧ w u 3 = h.val / 2^64 ⦄ := by
  have sp_lo_spec := @OrcaPrep.lo_spec; have sp_hi_spec := @OrcaPrep.hi_spec
  unfold math.u256_math.U256Muldiv.new
  step*
  have hl := l.hBounds; have hh := h.hBounds
  simp only [UScalarTy.numBits] at hl hh
  simp [V, w, Array.make, *]
  omega

theorem mul_core (vl vh nl nh : Nat) (h1 : vl < 2^64) (h2 : vh < 2^64) (h3 : nl < 2^64) (h4 : nh < 2^64) :
    let A := vl*nl; let B := vl*nh; let C := vh*nl; let D := vh*nh
    let c1 := A/2^64 + B%2^64 + C%2^64
    let c11 := D + c1/2^64 + B/2^64 + C/2^64
    c11 * 2^128 + (c1 % 2^64) * 2^64 + A % 2^64 = (vh*2^64+vl)*(nh*2^64+nl) ∧
    c11 < 2^128 ∧ A < 2^128 ∧ B < 2^128 ∧ C < 2^128 ∧ D < 2^128 ∧ c1 < 2^128 := by
  intro A B C D c1 c11
  have hA : A < 2^128 := by have := Nat.mul_lt_mul'' h1 h3; simp only [A]; omega
  have hB : B < 2^128 := by have := Nat.mul_lt_mul'' h1 h4; simp only [B]; omega
  have hC : C < 2^128 := by have := Nat.mul_lt_mul'' h2 h3; simp only [C]; omega
  have hD : D < 2^128 := by have := Nat.mul_lt_mul'' h2 h4; simp only [D]; omega
  have exp : (vh*2^64+vl)*(nh*2^64+nl) = A + (B + C) * 2^64 + D * 2^128 := by simp only [A,B,C,D]; ring
  have eA := Nat.div_add_mod A (2^64); have eB := Nat.div_add_mod B (2^64)
  have eC := Nat.div_add_mod C (2^64); have e1 := Nat.div_add_mod c1 (2^64)
  have hid : c11 * 2^128 + (c1 % 2^64) * 2^64 + A % 2^64 = (vh*2^64+vl)*(nh*2^64+nl) := by
    rw [exp]; simp only [c11, c1] at *; omega
  have hv : (vh*2^64+vl)*(nh*2^64+nl) < 2^128 * 2^128 :=
    Nat.mul_lt_mul'' (by omega) (by omega)
  refine ⟨hid, ?_, hA, hB, hC, hD, ?_⟩
  · have : c11 * 2^128 < 2^128 * 2^128 := by omega
    exact Nat.lt_of_mul_lt_mul_right this
  · simp only [c1]; have := Nat.mod_lt B (show 2^64 > 0 by norm_num)
    have := Nat.mod_lt C (show 2^64 > 0 by norm_num)
    have : A / 2^64 < 2^64 := Nat.div_lt_of_lt_mul (by omega)
    omega

set_option maxRecDepth 20000 in
theorem mul_u256_spec (v n : Std.U128) :
    math.u256_math.mul_u256 v n ⦃ u => V u = v.val * n.val ⦄ := by
  have sp_lo_u128_spec := @OrcaPrep.lo_u128_spec; have sp_hi_u128_spec := @OrcaPrep.hi_u128_spec; have sp_lo_spec := @OrcaPrep.lo_spec; have sp_hi_lo_spec := @OrcaPrep.hi_lo_spec; have sp_new_spec := @OrcaPrep.new_spec
  unfold math.u256_math.mul_u256
  have hv := v.hBounds; have hn := n.hBounds
  simp only [UScalarTy.numBits] at hv hn
  have := mul_core (v.val % 2^64) (v.val / 2^64) (n.val % 2^64) (n.val / 2^64)
    (Nat.mod_lt _ (by norm_num)) (Nat.div_lt_of_lt_mul (by omega))
    (Nat.mod_lt _ (by norm_num)) (Nat.div_lt_of_lt_mul (by omega))
  obtain ⟨hid, hc11, hA, hB, hC, hD, hc1⟩ := this
  have m : U128.max = 2^128 - 1 := by simp [U128.max, U128.numBits, UScalarTy.numBits]
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨c0, hc0⟩
  step as ⟨i2, hi2⟩
  step as ⟨a1, ha1⟩
  step as ⟨i3, hi3⟩
  step as ⟨b0, hb0⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step as ⟨c1, hc1'⟩
  step as ⟨i8, hi8⟩
  step as ⟨i9, hi9⟩
  step as ⟨c01, hc01⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11⟩
  step as ⟨i12, hi12⟩
  · simp only [hi10, hi11, hc1', hi6, hi7, hi4, hi5, hc0, ha1, hb0, hi, hi1, hi2, hi3, m] at *; omega
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14⟩
  · simp only [hi12, hi13, hi10, hi11, hc1', hi6, hi7, hi4, hi5, hc0, ha1, hb0, hi, hi1, hi2, hi3, m] at *; omega
  step as ⟨i15, hi15⟩
  step as ⟨c11, hc11'⟩
  · simp only [hi14, hi15, hi12, hi13, hi10, hi11, hc1', hi6, hi7, hi4, hi5, hc0, ha1, hb0, hi, hi1, hi2, hi3, m] at *; omega
  step as ⟨u, hu⟩
  rw [hu, hc11', hc01, hi14, hi15, hi12, hi13, hi10, hi11, hi8, hi9, hc1', hi6, hi7, hi4, hi5, hc0, ha1, hb0,
    hi, hi1, hi2, hi3]
  have hvn : v.val * n.val = (v.val / 2^64 * 2^64 + v.val % 2^64) * (n.val / 2^64 * 2^64 + n.val % 2^64) := by
    rw [Nat.div_add_mod', Nat.div_add_mod']
  rw [hvn, ← hid]; ring

theorem copy_spec (u : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.copy u ⦃ r => r = u ⦄ := by
  unfold math.u256_math.U256Muldiv.copy
  step*
  rcases u with ⟨⟨l, hl⟩⟩
  simp_all [Array.from_slice, Array.to_slice]

theorem shift_word_right_spec (u : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.shift_word_right u ⦃ r =>
      w r 0 = w u 1 ∧ w r 1 = w u 2 ∧ w r 2 = w u 3 ∧ w r 3 = 0 ⦄ := by
  have sp_new_spec := @OrcaPrep.new_spec
  unfold math.u256_math.U256Muldiv.shift_word_right math.u256_math.U256Muldiv.shift_word_right_loop
  simp only [math.u256_math.NUM_WORDS]
  step*
  clear sp_new_spec
  simp only [math.u256_math.U256Muldiv.shift_word_right_loop.body]
  repeat (rw [ProveLib.loop_unroll]; simp only [Aeneas.Std.bind_assoc]; (first | (apply ProveLib.range_next_some (h := by scalar_tac); intro _ _ _; try simp only at *) | apply ProveLib.range_next_none (h := by scalar_tac) | (apply ProveLib.rev_range_next_some (h := by scalar_tac); intro _ _; try simp only at *) | apply ProveLib.rev_range_next_none (h := by scalar_tac)); (try simp only []); step*)
  rcases u with ⟨⟨l, hl⟩⟩
  rcases result with ⟨⟨lr, hlr⟩⟩
  simp_all [w]

theorem w_lt (u : math.u256_math.U256Muldiv) (k : Nat) : w u k < 2^64 := by
  unfold w
  have := (u.items.val.getD k 0#u64).hBounds
  simpa [UScalarTy.numBits] using this

theorem loop0_96_spec (r : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.shift_right_loop0 96#u32 r ⦃ p =>
      p.1 = 32#u32 ∧ w p.2 0 = w r 1 ∧ w p.2 1 = w r 2 ∧ w p.2 2 = w r 3 ∧ w p.2 3 = 0 ⦄ := by
  have sp_shift_word_right_spec := @OrcaPrep.shift_word_right_spec
  unfold math.u256_math.U256Muldiv.shift_right_loop0
  rw [ProveLib.loop_unroll]
  simp only [math.u256_math.U256Muldiv.shift_right_loop0.body, math.u256_math.U64_RESOLUTION]
  rw [if_pos (by scalar_tac)]
  simp only [Aeneas.Std.bind_assoc]
  step as ⟨r1, h1, h2, h3, h4⟩
  step as ⟨s1, hs1⟩
  rw [ProveLib.loop_unroll]
  rw [if_neg (by scalar_tac)]
  rw [Aeneas.Std.bind_ok]
  rw [WP.spec_ok]
  refine ⟨?_, h1, h2, h3, h4⟩
  apply UScalar.eq_of_val_eq; simp [hs1]

theorem or_split (x y : Nat) (hx : x < 2^64) (hy : y < 2^64) :
    x >>> 32 ||| (y <<< 32) % 2^64 = x / 2^32 + (y % 2^32) * 2^32 := by
  rw [Nat.shiftRight_eq_div_pow, Nat.shiftLeft_eq]
  have : y * 2^32 % 2^64 = (y % 2^32) * 2^32 := by
    rw [show (2:Nat)^64 = 2^32 * 2^32 by norm_num, Nat.mul_comm (y % _), ← Nat.mul_mod_mul_left, Nat.mul_comm]
  rw [this, Nat.mul_comm, Nat.or_comm, ← Nat.two_pow_add_eq_or_of_lt (Nat.div_lt_of_lt_mul (by omega))]
  ring

theorem or_split64 (x y : Std.U64) :
    x.val >>> 32 ||| y.val <<< 32 % 18446744073709551616 = x.val / 4294967296 + y.val % 4294967296 * 4294967296 := by
  have hx := x.hBounds; have hy := y.hBounds
  simp only [UScalarTy.numBits] at hx hy
  have := or_split x.val y.val hx hy
  norm_num at this ⊢; exact this

theorem loop1_32_spec (r : math.u256_math.U256Muldiv) (e : Usize) (he : e.val = 3) :
    math.u256_math.U256Muldiv.shift_right_loop1 ⟨0#usize, e⟩ 32#u32 r ⦃ q =>
      w q 0 = w r 0 / 2^32 + (w r 1 % 2^32) * 2^32 ∧
      w q 1 = w r 1 / 2^32 + (w r 2 % 2^32) * 2^32 ∧
      w q 2 = w r 2 / 2^32 + (w r 3 % 2^32) * 2^32 ∧ w q 3 = w r 3 ⦄ := by
  unfold math.u256_math.U256Muldiv.shift_right_loop1
  simp only [math.u256_math.U256Muldiv.shift_right_loop1.body, math.u256_math.U64_RESOLUTION]
  repeat (rw [ProveLib.loop_unroll]; simp only [Aeneas.Std.bind_assoc]; (first | (apply ProveLib.range_next_some (h := by scalar_tac); intro _ _ _; try simp only at *) | apply ProveLib.range_next_none (h := by scalar_tac) | (apply ProveLib.rev_range_next_some (h := by scalar_tac); intro _ _; try simp only at *) | apply ProveLib.rev_range_next_none (h := by scalar_tac)); (try simp only []); step*)
  subst_vars
  have hlen := r.items.property
  simp_all [w, Aeneas.Std.Array.set_val_eq, List.getD_eq_getElem?_getD,
    U64.size, U64.numBits, UScalarTy.numBits]
  exact ⟨or_split64 _ _, or_split64 _ _, or_split64 _ _⟩

theorem w_set3 (q : math.u256_math.U256Muldiv) (v : Std.U64) (k : Nat) :
    w { items := q.items.set 3#usize v } k = if k = 3 then v.val else w q k := by
  have hl := q.items.property
  unfold w
  simp only [Aeneas.Std.Array.set_val_eq, List.getD_eq_getElem?_getD, List.getElem?_set]
  split_ifs with h <;> simp_all

theorem shift_right_96_spec (u : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.shift_right u 96#u32 ⦃ r => V r = V u / 2^96 ⦄ := by
  have sp_copy_spec := @OrcaPrep.copy_spec
  unfold math.u256_math.U256Muldiv.shift_right
  simp only [math.u256_math.NUM_WORDS, math.u256_math.U64_RESOLUTION]
  step*
  clear sp_copy_spec
  step with loop0_96_spec as ⟨sa, r1, hs, h0, h1, h2, h3⟩
  subst hs
  rw [if_neg (by decide)]
  step as ⟨e, he⟩
  step with loop1_32_spec as ⟨q, hq0, hq1, hq2, hq3⟩
  step*
  subst a_post
  subst result_post
  have e3 : i3.val = w q 3 := by
    rw [i3_post]; unfold w; have hl := q.items.property
    simp [List.getD_eq_getElem?_getD]
  have hu0 := w_lt result 0; have hu1 := w_lt result 1; have hu2 := w_lt result 2; have hu3 := w_lt result 3
  simp only [V, w_set3, ↓reduceIte, show (0:Nat) ≠ 3 by decide, show (1:Nat) ≠ 3 by decide,
    show (2:Nat) ≠ 3 by decide, i4_post, e3, Nat.shiftRight_eq_div_pow, hq0, hq1, hq2, hq3, h0, h1, h2, h3]
  omega


theorem num_words_spec (u : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.num_words u ⦃ n => (n.val ≤ 2 ↔ (w u 2 = 0 ∧ w u 3 = 0)) ⦄ := by
  unfold math.u256_math.U256Muldiv.num_words math.u256_math.U256Muldiv.num_words_loop
  step*
  simp only [math.u256_math.U256Muldiv.num_words_loop.body]
  all_goals (repeat' (first | (rw [ProveLib.loop_unroll]; simp only [Aeneas.Std.bind_assoc]; (first | (apply ProveLib.range_next_some (h := by scalar_tac); intro _ _ _; try simp only at *) | apply ProveLib.range_next_none (h := by scalar_tac) | (apply ProveLib.rev_range_next_some (h := by scalar_tac); intro _ _; try simp only at *) | apply ProveLib.rev_range_next_none (h := by scalar_tac)); (try simp only []); step*) | (split <;> try step*) | (simp only [ProveLib.lift_compare, bind_tc_ok]; try step*)))
  all_goals (have hl := u.items.property; subst_vars; simp_all [w, List.getD_eq_getElem?_getD])


theorem try_into_u128_spec (u : math.u256_math.U256Muldiv) :
    math.u256_math.U256Muldiv.try_into_u128 u ⦃ r =>
      (w u 2 = 0 ∧ w u 3 = 0) → ∃ x, r = .Ok x ∧ x.val = V u ⦄ := by
  have sp_num_words_spec := @OrcaPrep.num_words_spec
  unfold math.u256_math.U256Muldiv.try_into_u128 math.u256_math.U64_RESOLUTION
  step*
  clear sp_num_words_spec
  intro h2 h3
  refine ⟨i6, rfl, ?_⟩
  have e1 : i1.val = w u 1 := by
    rw [i1_post]; unfold w; have hl := u.items.property; simp [List.getD_eq_getElem?_getD]
  have e0 : i4.val = w u 0 := by
    rw [i4_post]; unfold w; have hl := u.items.property; simp [List.getD_eq_getElem?_getD]
  have b0 := w_lt u 0; have b1 := w_lt u 1
  have ei3 : i3.val = w u 1 * 2^64 := by
    rw [i3_post, i2_post, UScalar.cast_val_eq, Nat.shiftLeft_eq, e1]
    simp only [U128.size, U128.numBits, UScalarTy.numBits]
    rw [Nat.mod_eq_of_lt (by omega), Nat.mod_eq_of_lt (by omega)]
  have ei5 : i5.val = w u 0 := by
    rw [i5_post, UScalar.cast_val_eq, e0]; simp only [UScalarTy.numBits]; omega
  rw [i6_post, UScalar.val_or, ei3, ei5, Nat.mul_comm, ← Nat.two_pow_add_eq_or_of_lt b0]
  simp only [V, h2, h3]; ring


theorem V_small (u : math.u256_math.U256Muldiv) (h : V u < 2^128) : w u 2 = 0 ∧ w u 3 = 0 := by
  unfold V at h; constructor <;> omega

theorem mul_shift_96_spec (a b : Std.U128) (h : a.val * b.val / 2^96 < 2^128) :
    math.tick_math.mul_shift_96 a b ⦃ r => r.val = a.val * b.val / 2^96 ⦄ := by
  have sp_mul_u256_spec := @OrcaPrep.mul_u256_spec; have sp_shift_right_96_spec := @OrcaPrep.shift_right_96_spec; have sp_try_into_u128_spec := @OrcaPrep.try_into_u128_spec
  unfold math.tick_math.mul_shift_96
  step as ⟨m, hm⟩
  step as ⟨sr, hsr⟩
  step as ⟨t, ht⟩
  clear sp_mul_u256_spec sp_shift_right_96_spec sp_try_into_u128_spec
  have hs := V_small sr (by rw [hsr, hm]; exact h)
  obtain ⟨x, rfl, hx⟩ := ht hs.1 hs.2
  step*



theorem i32_bv_toNat (t : Std.I32) (h : 0 ≤ t.val) : t.bv.toNat = t.val.toNat := by
  have e : t.val = t.bv.toInt := rfl
  have c := BitVec.toInt_eq_toNat_cond t.bv
  have lt := t.bv.isLt
  rw [e] at h ⊢
  split at c <;> omega

/-- `tick & 2^k != 0` on a non-negative i32 is bit k of the tick. -/
theorem bit_ne (t m : Std.I32) (k : Nat) (h : 0 ≤ t.val) (hm : m.bv.toNat = 2^k) :
    ((t &&& m) != 0#i32) = t.val.toNat.testBit k := by
  have key : ((t &&& m) = 0#i32) ↔ t.val.toNat.testBit k = false := by
    rw [I32.eq_equiv_bv_eq, IScalar.bv_and, ← BitVec.toNat_inj, BitVec.toNat_and, hm, i32_bv_toNat t h,
      Nat.and_two_pow]
    cases t.val.toNat.testBit k <;> simp
  cases hb : t.val.toNat.testBit k
  · rw [hb] at key; simp [bne, key.mpr rfl]
  · rw [hb] at key
    have : ¬ (t &&& m) = 0#i32 := fun h0 => by have := key.mp h0; simp at this
    simp [bne, this]


def stepP (C : Nat) (b : Bool) (r : Nat) : Nat := if b then r * C / 2^96 else r

def P0 (a : Nat) : Nat := if a.testBit 0 then 79232123823359799118286999567 else 79228162514264337593543950336
def P1 (a : Nat) : Nat := stepP 79236085330515764027303304731 (a.testBit 1) (P0 a)
def P2 (a : Nat) : Nat := stepP 79244008939048815603706035061 (a.testBit 2) (P1 a)
def P3 (a : Nat) : Nat := stepP 79259858533276714757314932305 (a.testBit 3) (P2 a)
def P4 (a : Nat) : Nat := stepP 79291567232598584799939703904 (a.testBit 4) (P3 a)
def P5 (a : Nat) : Nat := stepP 79355022692464371645785046466 (a.testBit 5) (P4 a)
def P6 (a : Nat) : Nat := stepP 79482085999252804386437311141 (a.testBit 6) (P5 a)
def P7 (a : Nat) : Nat := stepP 79736823300114093921829183326 (a.testBit 7) (P6 a)
def P8 (a : Nat) : Nat := stepP 80248749790819932309965073892 (a.testBit 8) (P7 a)
def P9 (a : Nat) : Nat := stepP 81282483887344747381513967011 (a.testBit 9) (P8 a)
def P10 (a : Nat) : Nat := stepP 83390072131320151908154831281 (a.testBit 10) (P9 a)
def P11 (a : Nat) : Nat := stepP 87770609709833776024991924138 (a.testBit 11) (P10 a)
def P12 (a : Nat) : Nat := stepP 97234110755111693312479820773 (a.testBit 12) (P11 a)
def P13 (a : Nat) : Nat := stepP 119332217159966728226237229890 (a.testBit 13) (P12 a)
def P14 (a : Nat) : Nat := stepP 179736315981702064433883588727 (a.testBit 14) (P13 a)
def P15 (a : Nat) : Nat := stepP 407748233172238350107850275304 (a.testBit 15) (P14 a)
def P16 (a : Nat) : Nat := stepP 2098478828474011932436660412517 (a.testBit 16) (P15 a)
def P17 (a : Nat) : Nat := stepP 55581415166113811149459800483533 (a.testBit 17) (P16 a)
def P18 (a : Nat) : Nat := stepP 38992368544603139932233054999993551 (a.testBit 18) (P17 a)

theorem stepP_mono (C : Nat) (b : Bool) (r : Nat) (hC : 2^96 ≤ C) : r ≤ stepP C b r := by
  unfold stepP; split
  · apply Nat.le_div_iff_mul_le (by norm_num) |>.mpr; exact Nat.mul_le_mul_left _ hC
  · exact le_rfl

theorem P0_step (a : Nat) : P0 a ≤ P1 a := stepP_mono _ _ _ (by norm_num)
theorem P1_step (a : Nat) : P1 a ≤ P2 a := stepP_mono _ _ _ (by norm_num)
theorem P2_step (a : Nat) : P2 a ≤ P3 a := stepP_mono _ _ _ (by norm_num)
theorem P3_step (a : Nat) : P3 a ≤ P4 a := stepP_mono _ _ _ (by norm_num)
theorem P4_step (a : Nat) : P4 a ≤ P5 a := stepP_mono _ _ _ (by norm_num)
theorem P5_step (a : Nat) : P5 a ≤ P6 a := stepP_mono _ _ _ (by norm_num)
theorem P6_step (a : Nat) : P6 a ≤ P7 a := stepP_mono _ _ _ (by norm_num)
theorem P7_step (a : Nat) : P7 a ≤ P8 a := stepP_mono _ _ _ (by norm_num)
theorem P8_step (a : Nat) : P8 a ≤ P9 a := stepP_mono _ _ _ (by norm_num)
theorem P9_step (a : Nat) : P9 a ≤ P10 a := stepP_mono _ _ _ (by norm_num)
theorem P10_step (a : Nat) : P10 a ≤ P11 a := stepP_mono _ _ _ (by norm_num)
theorem P11_step (a : Nat) : P11 a ≤ P12 a := stepP_mono _ _ _ (by norm_num)
theorem P12_step (a : Nat) : P12 a ≤ P13 a := stepP_mono _ _ _ (by norm_num)
theorem P13_step (a : Nat) : P13 a ≤ P14 a := stepP_mono _ _ _ (by norm_num)
theorem P14_step (a : Nat) : P14 a ≤ P15 a := stepP_mono _ _ _ (by norm_num)
theorem P15_step (a : Nat) : P15 a ≤ P16 a := stepP_mono _ _ _ (by norm_num)
theorem P16_step (a : Nat) : P16 a ≤ P17 a := stepP_mono _ _ _ (by norm_num)
theorem P17_step (a : Nat) : P17 a ≤ P18 a := stepP_mono _ _ _ (by norm_num)
theorem P17_le (a : Nat) : P17 a ≤ P18 a := P17_step a
theorem P16_le (a : Nat) : P16 a ≤ P18 a := le_trans (P16_step a) (P17_le a)
theorem P15_le (a : Nat) : P15 a ≤ P18 a := le_trans (P15_step a) (P16_le a)
theorem P14_le (a : Nat) : P14 a ≤ P18 a := le_trans (P14_step a) (P15_le a)
theorem P13_le (a : Nat) : P13 a ≤ P18 a := le_trans (P13_step a) (P14_le a)
theorem P12_le (a : Nat) : P12 a ≤ P18 a := le_trans (P12_step a) (P13_le a)
theorem P11_le (a : Nat) : P11 a ≤ P18 a := le_trans (P11_step a) (P12_le a)
theorem P10_le (a : Nat) : P10 a ≤ P18 a := le_trans (P10_step a) (P11_le a)
theorem P9_le (a : Nat) : P9 a ≤ P18 a := le_trans (P9_step a) (P10_le a)
theorem P8_le (a : Nat) : P8 a ≤ P18 a := le_trans (P8_step a) (P9_le a)
theorem P7_le (a : Nat) : P7 a ≤ P18 a := le_trans (P7_step a) (P8_le a)
theorem P6_le (a : Nat) : P6 a ≤ P18 a := le_trans (P6_step a) (P7_le a)
theorem P5_le (a : Nat) : P5 a ≤ P18 a := le_trans (P5_step a) (P6_le a)
theorem P4_le (a : Nat) : P4 a ≤ P18 a := le_trans (P4_step a) (P5_le a)
theorem P3_le (a : Nat) : P3 a ≤ P18 a := le_trans (P3_step a) (P4_le a)
theorem P2_le (a : Nat) : P2 a ≤ P18 a := le_trans (P2_step a) (P3_le a)
theorem P1_le (a : Nat) : P1 a ≤ P18 a := le_trans (P1_step a) (P2_le a)
theorem P0_le (a : Nat) : P0 a ≤ P18 a := le_trans (P0_step a) (P1_le a)

theorem cond_mul (b : Bool) (r C : Std.U128) (h : b = true → r.val * C.val / 2^96 < 2^128) :
    (if b then math.tick_math.mul_shift_96 r C else ok r) ⦃ r' => r'.val = stepP C.val b r.val ⦄ := by
  cases b
  · simp [stepP]
  · simp only [ite_true, stepP]; exact mul_shift_96_spec r C (h rfl)

theorem ite_ok {α} (b : Bool) (x y : α) : (if b then ok x else ok y : Result α) = ok (if b then x else y) := by
  cases b <;> rfl

theorem pos_spec (t : Std.I32) (h0 : 0 ≤ t.val) (hf : P18 t.val.toNat < 2^128) :
    math.tick_math.get_sqrt_price_positive_tick t ⦃ r => r.val = P18 t.val.toNat / 2^32 ⦄ := by
  unfold math.tick_math.get_sqrt_price_positive_tick
  simp only [lift, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok]
  simp only [bit_ne t 1#i32 0 h0 (by decide), bit_ne t 2#i32 1 h0 (by decide), bit_ne t 4#i32 2 h0 (by decide), bit_ne t 8#i32 3 h0 (by decide), bit_ne t 16#i32 4 h0 (by decide), bit_ne t 32#i32 5 h0 (by decide), bit_ne t 64#i32 6 h0 (by decide), bit_ne t 128#i32 7 h0 (by decide), bit_ne t 256#i32 8 h0 (by decide), bit_ne t 512#i32 9 h0 (by decide), bit_ne t 1024#i32 10 h0 (by decide), bit_ne t 2048#i32 11 h0 (by decide), bit_ne t 4096#i32 12 h0 (by decide), bit_ne t 8192#i32 13 h0 (by decide), bit_ne t 16384#i32 14 h0 (by decide), bit_ne t 32768#i32 15 h0 (by decide), bit_ne t 65536#i32 16 h0 (by decide), bit_ne t 131072#i32 17 h0 (by decide), bit_ne t 262144#i32 18 h0 (by decide)]
  simp only [ite_ok, Aeneas.Std.bind_ok, Aeneas.Std.bind_tc_ok]
  generalize ht : t.val.toNat = a at *
  have hv0 : (if a.testBit 0 then (79232123823359799118286999567#u128 : Std.U128) else 79228162514264337593543950336#u128).val = P0 a := by unfold P0; split <;> rfl
  generalize (if a.testBit 0 then (79232123823359799118286999567#u128 : Std.U128) else 79228162514264337593543950336#u128) = r0 at *
  step with cond_mul as ⟨r1, hr1⟩
  · intro hb; rw [hv0]
    have e : P1 a = P0 a * 79236085330515764027303304731 / 2^96 := by simp [P1, stepP, hb]
    show P0 a * 79236085330515764027303304731 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P1_le a) hf
  have hv1 : r1.val = P1 a := by rw [hr1, hv0]; rfl
  step with cond_mul as ⟨r2, hr2⟩
  · intro hb; rw [hv1]
    have e : P2 a = P1 a * 79244008939048815603706035061 / 2^96 := by simp [P2, stepP, hb]
    show P1 a * 79244008939048815603706035061 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P2_le a) hf
  have hv2 : r2.val = P2 a := by rw [hr2, hv1]; rfl
  step with cond_mul as ⟨r3, hr3⟩
  · intro hb; rw [hv2]
    have e : P3 a = P2 a * 79259858533276714757314932305 / 2^96 := by simp [P3, stepP, hb]
    show P2 a * 79259858533276714757314932305 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P3_le a) hf
  have hv3 : r3.val = P3 a := by rw [hr3, hv2]; rfl
  step with cond_mul as ⟨r4, hr4⟩
  · intro hb; rw [hv3]
    have e : P4 a = P3 a * 79291567232598584799939703904 / 2^96 := by simp [P4, stepP, hb]
    show P3 a * 79291567232598584799939703904 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P4_le a) hf
  have hv4 : r4.val = P4 a := by rw [hr4, hv3]; rfl
  step with cond_mul as ⟨r5, hr5⟩
  · intro hb; rw [hv4]
    have e : P5 a = P4 a * 79355022692464371645785046466 / 2^96 := by simp [P5, stepP, hb]
    show P4 a * 79355022692464371645785046466 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P5_le a) hf
  have hv5 : r5.val = P5 a := by rw [hr5, hv4]; rfl
  step with cond_mul as ⟨r6, hr6⟩
  · intro hb; rw [hv5]
    have e : P6 a = P5 a * 79482085999252804386437311141 / 2^96 := by simp [P6, stepP, hb]
    show P5 a * 79482085999252804386437311141 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P6_le a) hf
  have hv6 : r6.val = P6 a := by rw [hr6, hv5]; rfl
  step with cond_mul as ⟨r7, hr7⟩
  · intro hb; rw [hv6]
    have e : P7 a = P6 a * 79736823300114093921829183326 / 2^96 := by simp [P7, stepP, hb]
    show P6 a * 79736823300114093921829183326 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P7_le a) hf
  have hv7 : r7.val = P7 a := by rw [hr7, hv6]; rfl
  step with cond_mul as ⟨r8, hr8⟩
  · intro hb; rw [hv7]
    have e : P8 a = P7 a * 80248749790819932309965073892 / 2^96 := by simp [P8, stepP, hb]
    show P7 a * 80248749790819932309965073892 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P8_le a) hf
  have hv8 : r8.val = P8 a := by rw [hr8, hv7]; rfl
  step with cond_mul as ⟨r9, hr9⟩
  · intro hb; rw [hv8]
    have e : P9 a = P8 a * 81282483887344747381513967011 / 2^96 := by simp [P9, stepP, hb]
    show P8 a * 81282483887344747381513967011 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P9_le a) hf
  have hv9 : r9.val = P9 a := by rw [hr9, hv8]; rfl
  step with cond_mul as ⟨r10, hr10⟩
  · intro hb; rw [hv9]
    have e : P10 a = P9 a * 83390072131320151908154831281 / 2^96 := by simp [P10, stepP, hb]
    show P9 a * 83390072131320151908154831281 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P10_le a) hf
  have hv10 : r10.val = P10 a := by rw [hr10, hv9]; rfl
  step with cond_mul as ⟨r11, hr11⟩
  · intro hb; rw [hv10]
    have e : P11 a = P10 a * 87770609709833776024991924138 / 2^96 := by simp [P11, stepP, hb]
    show P10 a * 87770609709833776024991924138 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P11_le a) hf
  have hv11 : r11.val = P11 a := by rw [hr11, hv10]; rfl
  step with cond_mul as ⟨r12, hr12⟩
  · intro hb; rw [hv11]
    have e : P12 a = P11 a * 97234110755111693312479820773 / 2^96 := by simp [P12, stepP, hb]
    show P11 a * 97234110755111693312479820773 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P12_le a) hf
  have hv12 : r12.val = P12 a := by rw [hr12, hv11]; rfl
  step with cond_mul as ⟨r13, hr13⟩
  · intro hb; rw [hv12]
    have e : P13 a = P12 a * 119332217159966728226237229890 / 2^96 := by simp [P13, stepP, hb]
    show P12 a * 119332217159966728226237229890 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P13_le a) hf
  have hv13 : r13.val = P13 a := by rw [hr13, hv12]; rfl
  step with cond_mul as ⟨r14, hr14⟩
  · intro hb; rw [hv13]
    have e : P14 a = P13 a * 179736315981702064433883588727 / 2^96 := by simp [P14, stepP, hb]
    show P13 a * 179736315981702064433883588727 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P14_le a) hf
  have hv14 : r14.val = P14 a := by rw [hr14, hv13]; rfl
  step with cond_mul as ⟨r15, hr15⟩
  · intro hb; rw [hv14]
    have e : P15 a = P14 a * 407748233172238350107850275304 / 2^96 := by simp [P15, stepP, hb]
    show P14 a * 407748233172238350107850275304 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P15_le a) hf
  have hv15 : r15.val = P15 a := by rw [hr15, hv14]; rfl
  step with cond_mul as ⟨r16, hr16⟩
  · intro hb; rw [hv15]
    have e : P16 a = P15 a * 2098478828474011932436660412517 / 2^96 := by simp [P16, stepP, hb]
    show P15 a * 2098478828474011932436660412517 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P16_le a) hf
  have hv16 : r16.val = P16 a := by rw [hr16, hv15]; rfl
  step with cond_mul as ⟨r17, hr17⟩
  · intro hb; rw [hv16]
    have e : P17 a = P16 a * 55581415166113811149459800483533 / 2^96 := by simp [P17, stepP, hb]
    show P16 a * 55581415166113811149459800483533 / 2^96 < 2^128
    rw [← e]; exact lt_of_le_of_lt (P17_le a) hf
  have hv17 : r17.val = P17 a := by rw [hr17, hv16]; rfl
  step with cond_mul as ⟨r18, hr18⟩
  · intro hb; rw [hv17]
    have e : P18 a = P17 a * 38992368544603139932233054999993551 / 2^96 := by simp [P18, stepP, hb]
    show P17 a * 38992368544603139932233054999993551 / 2^96 < 2^128
    rw [← e]; exact hf
  have hv18 : r18.val = P18 a := by rw [hr18, hv17]; rfl
  step*

def stepN (C : Nat) (b : Bool) (r : Nat) : Nat := if b then r * C / 2^64 else r

def N0 (a : Nat) : Nat := if a.testBit 0 then 18445821805675392311 else 18446744073709551616
def N1 (a : Nat) : Nat := stepN 18444899583751176498 (a.testBit 1) (N0 a)
def N2 (a : Nat) : Nat := stepN 18443055278223354162 (a.testBit 2) (N1 a)
def N3 (a : Nat) : Nat := stepN 18439367220385604838 (a.testBit 3) (N2 a)
def N4 (a : Nat) : Nat := stepN 18431993317065449817 (a.testBit 4) (N3 a)
def N5 (a : Nat) : Nat := stepN 18417254355718160513 (a.testBit 5) (N4 a)
def N6 (a : Nat) : Nat := stepN 18387811781193591352 (a.testBit 6) (N5 a)
def N7 (a : Nat) : Nat := stepN 18329067761203520168 (a.testBit 7) (N6 a)
def N8 (a : Nat) : Nat := stepN 18212142134806087854 (a.testBit 8) (N7 a)
def N9 (a : Nat) : Nat := stepN 17980523815641551639 (a.testBit 9) (N8 a)
def N10 (a : Nat) : Nat := stepN 17526086738831147013 (a.testBit 10) (N9 a)
def N11 (a : Nat) : Nat := stepN 16651378430235024244 (a.testBit 11) (N10 a)
def N12 (a : Nat) : Nat := stepN 15030750278693429944 (a.testBit 12) (N11 a)
def N13 (a : Nat) : Nat := stepN 12247334978882834399 (a.testBit 13) (N12 a)
def N14 (a : Nat) : Nat := stepN 8131365268884726200 (a.testBit 14) (N13 a)
def N15 (a : Nat) : Nat := stepN 3584323654723342297 (a.testBit 15) (N14 a)
def N16 (a : Nat) : Nat := stepN 696457651847595233 (a.testBit 16) (N15 a)
def N17 (a : Nat) : Nat := stepN 26294789957452057 (a.testBit 17) (N16 a)
def N18 (a : Nat) : Nat := stepN 37481735321082 (a.testBit 18) (N17 a)

theorem stepN_le (C : Nat) (b : Bool) (r : Nat) (hC : C < 2^64) : stepN C b r ≤ r := by
  unfold stepN; split
  · apply Nat.div_le_of_le_mul; rw [Nat.mul_comm]; exact Nat.mul_le_mul_right _ hC.le
  · exact le_rfl

theorem cond_mulN (b : Bool) (r C : Std.U128) (hr : r.val ≤ 2^64) (hC : C.val < 2^64) :
    (if b then (do let i ← r * C; i >>> 64#i32) else ok r) ⦃ r' => r'.val = stepN C.val b r.val ∧ r'.val ≤ 2^64 ⦄ := by
  cases b
  · simp only [stepN]; simp; omega
  · simp only [ite_true]
    have hm : r.val * C.val ≤ U128.max := by
      have : r.val * C.val ≤ 2^64 * (2^64 - 1) := Nat.mul_le_mul hr (by omega)
      simp only [U128.max, U128.numBits, UScalarTy.numBits]; omega
    step*
    have := stepN_le C.val true r.val hC
    simp only [stepN, ite_true] at this ⊢
    rw [r'_post, i_post, Nat.shiftRight_eq_div_pow]
    exact ⟨rfl, le_trans this hr⟩

theorem abs_spec (t : Std.I32) (h : -2147483647 ≤ t.val) :
    core.num.I32.abs t ⦃ r => r.val = t.val.natAbs ⦄ := by
  unfold core.num.I32.abs
  obtain ⟨x, hx⟩ : ∃ x : Int, x = (t.val.natAbs : Int) := ⟨_, rfl⟩
  rw [← hx]
  have tb := t.hBounds
  have hin : IScalar.inBounds IScalarTy.I32 x := by
    unfold IScalar.inBounds; simp only [IScalarTy.numBits] at *; omega
  have hb := IScalar.tryMkOpt_eq IScalarTy.I32 x
  unfold IScalar.tryMk Result.ofOption
  revert hb
  rcases IScalar.tryMkOpt IScalarTy.I32 x with _ | y
  · intro hb; exact absurd hin hb
  · intro hb; simp only [WP.spec_ok]; exact hb.1

theorem neg_spec (t : Std.I32) (h0 : t.val < 0) (h1 : -2147483647 ≤ t.val) :
    math.tick_math.get_sqrt_price_negative_tick t ⦃ r => r.val = N18 t.val.natAbs ⦄ := by
  unfold math.tick_math.get_sqrt_price_negative_tick
  step with abs_spec as ⟨x, hxv⟩
  have hx : 0 ≤ x.val := by rw [hxv]; omega
  simp only [lift, Aeneas.Std.bind_ok]
  simp only [bit_ne x 1#i32 0 hx (by decide), bit_ne x 2#i32 1 hx (by decide), bit_ne x 4#i32 2 hx (by decide), bit_ne x 8#i32 3 hx (by decide), bit_ne x 16#i32 4 hx (by decide), bit_ne x 32#i32 5 hx (by decide), bit_ne x 64#i32 6 hx (by decide), bit_ne x 128#i32 7 hx (by decide), bit_ne x 256#i32 8 hx (by decide), bit_ne x 512#i32 9 hx (by decide), bit_ne x 1024#i32 10 hx (by decide), bit_ne x 2048#i32 11 hx (by decide), bit_ne x 4096#i32 12 hx (by decide), bit_ne x 8192#i32 13 hx (by decide), bit_ne x 16384#i32 14 hx (by decide), bit_ne x 32768#i32 15 hx (by decide), bit_ne x 65536#i32 16 hx (by decide), bit_ne x 131072#i32 17 hx (by decide), bit_ne x 262144#i32 18 hx (by decide)]
  simp only [ite_ok, Aeneas.Std.bind_ok]
  have ha : x.val.toNat = t.val.natAbs := by rw [hxv]; simp only [Int.toNat_natCast]
  rw [ha]
  generalize t.val.natAbs = a at *
  have hv0 : (if a.testBit 0 then (18445821805675392311#u128 : Std.U128) else 18446744073709551616#u128).val = N0 a := by unfold N0; split <;> rfl
  have hb0 : (if a.testBit 0 then (18445821805675392311#u128 : Std.U128) else 18446744073709551616#u128).val ≤ 2^64 := by split <;> decide
  generalize (if a.testBit 0 then (18445821805675392311#u128 : Std.U128) else 18446744073709551616#u128) = r0 at *
  step with cond_mulN as ⟨r1, hr1, hb1⟩
  all_goals first | exact hb0 | decide | skip
  have hv1 : r1.val = N1 a := by rw [hr1, hv0]; rfl
  step with cond_mulN as ⟨r2, hr2, hb2⟩
  all_goals first | exact hb1 | decide | skip
  have hv2 : r2.val = N2 a := by rw [hr2, hv1]; rfl
  step with cond_mulN as ⟨r3, hr3, hb3⟩
  all_goals first | exact hb2 | decide | skip
  have hv3 : r3.val = N3 a := by rw [hr3, hv2]; rfl
  step with cond_mulN as ⟨r4, hr4, hb4⟩
  all_goals first | exact hb3 | decide | skip
  have hv4 : r4.val = N4 a := by rw [hr4, hv3]; rfl
  step with cond_mulN as ⟨r5, hr5, hb5⟩
  all_goals first | exact hb4 | decide | skip
  have hv5 : r5.val = N5 a := by rw [hr5, hv4]; rfl
  step with cond_mulN as ⟨r6, hr6, hb6⟩
  all_goals first | exact hb5 | decide | skip
  have hv6 : r6.val = N6 a := by rw [hr6, hv5]; rfl
  step with cond_mulN as ⟨r7, hr7, hb7⟩
  all_goals first | exact hb6 | decide | skip
  have hv7 : r7.val = N7 a := by rw [hr7, hv6]; rfl
  step with cond_mulN as ⟨r8, hr8, hb8⟩
  all_goals first | exact hb7 | decide | skip
  have hv8 : r8.val = N8 a := by rw [hr8, hv7]; rfl
  step with cond_mulN as ⟨r9, hr9, hb9⟩
  all_goals first | exact hb8 | decide | skip
  have hv9 : r9.val = N9 a := by rw [hr9, hv8]; rfl
  step with cond_mulN as ⟨r10, hr10, hb10⟩
  all_goals first | exact hb9 | decide | skip
  have hv10 : r10.val = N10 a := by rw [hr10, hv9]; rfl
  step with cond_mulN as ⟨r11, hr11, hb11⟩
  all_goals first | exact hb10 | decide | skip
  have hv11 : r11.val = N11 a := by rw [hr11, hv10]; rfl
  step with cond_mulN as ⟨r12, hr12, hb12⟩
  all_goals first | exact hb11 | decide | skip
  have hv12 : r12.val = N12 a := by rw [hr12, hv11]; rfl
  step with cond_mulN as ⟨r13, hr13, hb13⟩
  all_goals first | exact hb12 | decide | skip
  have hv13 : r13.val = N13 a := by rw [hr13, hv12]; rfl
  step with cond_mulN as ⟨r14, hr14, hb14⟩
  all_goals first | exact hb13 | decide | skip
  have hv14 : r14.val = N14 a := by rw [hr14, hv13]; rfl
  step with cond_mulN as ⟨r15, hr15, hb15⟩
  all_goals first | exact hb14 | decide | skip
  have hv15 : r15.val = N15 a := by rw [hr15, hv14]; rfl
  step with cond_mulN as ⟨r16, hr16, hb16⟩
  all_goals first | exact hb15 | decide | skip
  have hv16 : r16.val = N16 a := by rw [hr16, hv15]; rfl
  step with cond_mulN as ⟨r17, hr17, hb17⟩
  all_goals first | exact hb16 | decide | skip
  have hv17 : r17.val = N17 a := by rw [hr17, hv16]; rfl
  step with cond_mulN as ⟨r18, hr18, hb18⟩
  all_goals first | exact hb17 | decide | skip
  have hv18 : r18.val = N18 a := by rw [hr18, hv17]; rfl
  exact hv18


def tblP : List Nat := [79228162514264337593543950336, 79232123823359799118286999567, 79236085330515764027303304731, 79240047035742135098198828266, 79244008939048815603706035061, 79247971040445709311708648149, 79251933339942720485266405664, 79255895837549753882639819013, 79259858533276714757314932305, 79263821427133508858028082995, 79267784519130042428790663798, 79271747809276222208913885803, 79275711297581955433033542864, 79279674984057149831134777192, 79283638868711713628576846217, 79287602951555555546117890668, 79291567232598584799939703904, 79295531711850711101672502460, 79299496389321844658419697874, 79303461265021896172782669709, 79307426338960776842885539843, 79311391611148398362399947976, 79315357081594672920569828397, 79319322750309513202236187970, 79323288617302832387861885380, 79327254682584544153556411589, 79331220946164562671100671568, 79335187408052802607971767230, 79339154068259179127367781635, 79343120926793607888232564407, 79347087983666005045280518412, 79351055238886287249021387662, 79355022692464371645785046466, 79358990344410175877746289803, 79362958194733618082949624970, 79366926243444616895334064431, 79370894490553091444757919932, 79374862936068961357023597837, 79378831580002146753902395724, 79382800422362568253159300196, 79386769463160146968577785964, 79390738702404804509984616126, 79394708140106462983274643742, 79398677776275044990435614588, 79402647610920473629572971206, 79406617644052672494934658150, 79410587875681565676935928502, 79414558305817077762184151614, 79418528934469133833503622097, 79422499761647659469960370032, 79426470787362580746886972459, 79430442011623824235907366068, 79434413434441317004961661155, 79438385055824986618330956804, 79442356875784761136662157321, 79446328894330569116992789899, 79450301111472339612775823537, 79454273527220002173904489178, 79458246141583486846737101119, 79462218954572724174121879627, 79466191966197645195421774829, 79470165176468181446539291815, 79474138585394264959941317005, 79478112192985828264683945743, 79482085999252804386437311141, 79486060004205126847510414141, 79490034207852729666875954872, 79494008610205547360195165182, 79497983211273514939842642467, 79501958011066567914931184699, 79505933009594642291336626730, 79509908206867674571722677816, 79513883602895601755565760393, 79517859197688361339179850084, 79521834991255891315741316969, 79525810983608130175313768069, 79529787174755016904872891101, 79533763564706490988331299446, 79537740153472492406563378388, 79541716941062961637430132574, 79545693927487839655804034729, 79549671112757067933593875590, 79553648496880588439769615132, 79557626079868343640387234977, 79561603861730276498613592092, 79565581842476330474751273700, 79569560022116449526263453452, 79573538400660578107798748827, 79577516978118661171216079797, 79581495754500644165609528702, 79585474729816473037333201405, 79589453904076094230026089655, 79593433277289454684636934725, 79597412849466501839449092264, 79601392620617183630105398417, 79605372590751448489633037172, 79609352759879245348468408959, 79613333128010523634482000478, 79617313695155233273003255799, 79621294461323324686845448677, 79625275426524748796330556124, 79629256590769457019314133221, 79633237954067401271210189180, 79637219516428533965016064634, 79641201277862808011337310199, 79645183238380176818412566240, 79649165397990594292138443930, 79653147756704014836094407497, 79657130314530393351567657774, 79661113071479685237578016938, 79665096027561846390902814538, 79669079182786833206101774738, 79673062537164602575541904822, 79677046090705111889422384919, 79681029843418319035799459012, 79685013795314182400611327156, 79688997946402660867703038957, 79692982296693713818851388288, 79696966846197301133789809261, 79700951594923383190233273426, 79704936542881920863903188242, 79708921690082875528552296754, 79712907036536209055989578560, 79716892582251883816105151983, 79720878327239862676895177518, 79724864271510109004486762499, 79728850415072586663162867034, 79732836757937260015387211174, 79736823300114093921829183326, 79740810041613053741388749899, 79744796982444105331221366244, 79748784122617215046762888773, 79752771462142349741754488380, 79756759001029476768267565062, 79760746739288563976728663828, 79764734676929579715944391818, 79768722813962492833126336695, 79772711150397272673915986257, 79776699686243889082409649329, 79780688421512312401183377856, 79784677356212513471317890293, 79788666490354463632423496194, 79792655823948134722665022081, 79796645357003499078786738542, 79800635089530529536137288585, 79804625021539199428694617219, 79808615153039482589090902314, 79812605484041353348637486679, 79816596014554786537349811403, 79820586744589757483972350428, 79824577674156242016003546384, 79828568803264216459720747662, 79832560131923657640205146739, 79836551660144542881366719737, 79840543387936850005969167253, 79844535315310557335654856409, 79848527442275643690969764170, 79852519768842088391388421895, 79856512295019871255338861145, 79860505020818972600227560735, 79864497946249373242464395034, 79868491071321054497487583494, 79872484396043998179788641472, 79876477920428186602937332251, 79880471644483602579606620336, 79884465568220229421597625984, 79888459691648050939864580998, 79892454014777051444539785746, 79896448537617215744958567457, 79900443260178529149684239724, 79904438182470977466533063313, 79908433304504547002599208149, 79912428626289224564279716619, 79916424147834997457299468070, 79920419869151853486736144589, 79924415790249780957045198015, 79928411911138768672084818206, 79932408231828805935140902538, 79936404752329882548952026687, 79940401472651988815734416627, 79944398392805115537206921889, 79948395512799254014615990068, 79952392832644396048760642581, 79956390352350533940017451666, 79960388071927660488365518645, 79964385991385768993411453411, 79968384110734853254414355197, 79972382429984907570310794557, 79976380949145926739739796632, 79980379668227906061067825636, 79984378587240841332413770611, 79988377706194728851673932418, 79992377025099565416547011992, 79996376543965348324559099814, 80000376262802075373088666693, 80004376181619744859391555724, 80008376300428355580625975559, 80012376619237906833877494880, 80016377138058398416184038156, 80020377856899830624560882628, 80024378775772204256025656560, 80028379894685520607623338717, 80032381213649781476451259125, 80036382732674989159684101050, 80040384451771146454598904251, 80044386370948256658600069461, 80048388490216323569244364140, 80052390809585351484265929466, 80056393329065345201601288579, 80060396048666310019414356061, 80064398968398251736121448708, 80068402088271176650416297496, 80072405408295091561295060851, 80076408928480003768081339126, 80080412648835921070451190358, 80084416569372851768458147259, 80088420690100804662558235477, 80092425011029789053634993074, 80096429532169814743024491300, 80100434253530892032540356574, 80104439175123031724498793749, 80108444296956245121743610609, 80112449619040544027671243627, 80116455141385940746255784969, 80120460864002448082074010754, 80124466786900079340330410550, 80128472910088848326882218154, 80132479233578769348264443590, 80136485757379857211714906375, 80140492481502127225199270033, 80144499405955595197436077866, 80148506530750277437921789960, 80152513855896190756955821474, 80156521381403352465665582139, 80160529107281780376031517056, 80164537033541492800912148697, 80168545160192508554069120207, 80172553487244846950192239912, 80176562014708527804924527118, 80180570742593571434887259135, 80184579670909998657705019573, 80188588799667830792030747864, 80192598128877089657570790074, 80196607658547797575109950937, 80200617388689977366536547152, 80204627319313652354867461932, 80208637450428846364273200807, 80212647782045583720102948677, 80216658314173889248909628127, 80220669046823788278474958973, 80224679980005306637834519089, 80228691113728470657302806468, 80232702448003307168498302541, 80236713982839843504368536749, 80240725718248107499215152370, 80244737654238127488718973602]
def tblN : List Nat := [18446744073709551616, 18445821805675392311, 18444899583751176498, 18443977407934598850, 18443055278223354162, 18442133194615137336, 18441211157107643397, 18440289165698567478, 18439367220385604838, 18438445321166450835, 18437523468038800957, 18436601661000350799, 18435679900048796077, 18434758185181832615, 18433836516397156361, 18432914893692463368, 18431993317065449817, 18431071786513811988, 18430150302035246292, 18429228863627449242, 18428307471288117479, 18427386125014947747, 18426464824805636915, 18425543570657881958, 18424622362569379978, 18423701200537828177, 18422780084560923885, 18421859014636364540, 18420937990761847700, 18420017012935071032, 18419096081153732326, 18418175195415529478, 18417254355718160513, 18416333562059323549, 18415412814436716840, 18414492112848038744, 18413571457290987741, 18412650847763262418, 18411730284262561484, 18410809766786583758, 18409889295333028183, 18408968869899593801, 18408048490483979784, 18407128157083885411, 18406207869697010083, 18405287628321053305, 18404367432953714711, 18403447283592694035, 18402527180235691143, 18401607122880405996, 18400687111524538688, 18399767146165789416, 18398847226801858501, 18397927353430446371, 18397007526049253576, 18396087744655980772, 18395168009248328744, 18394248319823998374, 18393328676380690674, 18392409078916106763, 18391489527427947879, 18390570021913915370, 18389650562371710707, 18388731148799035466, 18387811781193591352, 18386892459553080162, 18385973183875203831, 18385053954157664395, 18384134770398164014, 18383215632594404954, 18382296540744089604, 18381377494844920461, 18380458494894600146, 18379539540890831380, 18378620632831317013, 18377701770713760003, 18376782954535863426, 18375864184295330469, 18374945459989864439, 18374026781617168751, 18373108149174946946, 18372189562660902662, 18371271022072739671, 18370352527408161845, 18369434078664873183, 18368515675840577787, 18367597318932979885, 18366679007939783808, 18365760742858694016, 18364842523687415068, 18363924350423651650, 18363006223065108557, 18362088141609490701, 18361170106054503106, 18360252116397850915, 18359334172637239381, 18358416274770373881, 18357498422794959888, 18356580616708703009, 18355662856509308956, 18354745142194483561, 18353827473761932763, 18352909851209362624, 18351992274534479313, 18351074743734989126, 18350157258808598456, 18349239819753013824, 18348322426565941860, 18347405079245089315, 18346487777788163043, 18345570522192870028, 18344653312456917351, 18343736148578012228, 18342819030553861966, 18341901958382174009, 18340984932060655900, 18340067951587015306, 18339151016958960003, 18338234128174197887, 18337317285230436959, 18336400488125385349, 18335483736856751285, 18334567031422243124, 18333650371819569328, 18332733758046438480, 18331817190100559271, 18330900667979640515, 18329984191681391131, 18329067761203520168, 18328151376543736763, 18327235037699750192, 18326318744669269835, 18325402497450005191, 18324486296039665868, 18323570140435961594, 18322654030636602206, 18321737966639297666, 18320821948441758033, 18319905976041693496, 18318990049436814350, 18318074168624831012, 18317158333603454004, 18316242544370393972, 18315326800923361667, 18314411103260067967, 18313495451378223846, 18312579845275540412, 18311664284949728872, 18310748770398500561, 18309833301619566915, 18308917878610639497, 18308002501369429971, 18307087169893650133, 18306171884181011872, 18305256644229227209, 18304341450036008271, 18303426301599067302, 18302511198916116658, 18301596141984868815, 18300681130803036354, 18299766165368331985, 18298851245678468510, 18297936371731158867, 18297021543524116097, 18296106761055053362, 18295192024321683929, 18294277333321721189, 18293362688052878640, 18292448088512869904, 18291533534699408701, 18290619026610208882, 18289704564242984401, 18288790147595449337, 18287875776665317869, 18286961451450304306, 18286047171948123056, 18285132938156488658, 18284218750073115746, 18283304607695719085, 18282390511022013543, 18281476460049714112, 18280562454776535890, 18279648495200194093, 18278734581318404048, 18277820713128881206, 18276906890629341116, 18275993113817499455, 18275079382691072008, 18274165697247774678, 18273252057485323475, 18272338463401434533, 18271424914993824092, 18270511412260208517, 18269597955198304265, 18268684543805827933, 18267771178080496215, 18266857858020025930, 18265944583622134001, 18265031354884537475, 18264118171804953505, 18263205034381099367, 18262291942610692438, 18261378896491450221, 18260465896021090328, 18259552941197330487, 18258640032017888538, 18257727168480482438, 18256814350582830254, 18255901578322650175, 18254988851697660489, 18254076170705579616, 18253163535344126076, 18252250945611018514, 18251338401503975678, 18250425903020716442, 18249513450158959781, 18248601042916424800, 18247688681290830700, 18246776365279896809, 18245864094881342565, 18244951870092887521, 18244039690912251339, 18243127557337153804, 18242215469365314807, 18241303426994454362, 18240391430222292581, 18239479479046549706, 18238567573464946085, 18237655713475202186, 18236743899075038581, 18235832130262175967, 18234920407034335146, 18234008729389237045, 18233097097324602688, 18232185510838153229, 18231273969927609926, 18230362474590694159, 18229451024825127412, 18228539620628631296, 18227628261998927519, 18226716948933737923, 18225805681430784442, 18224894459487789143, 18223983283102474194, 18223072152272561885, 18222161066995774616, 18221250027269834903, 18220339033092465369, 18219428084461388764, 18218517181374327937, 18217606323829005863, 18216695511823145622, 18215784745354470416, 18214874024420703551, 18213963349019568458, 18213052719148788671]
def stP (C : Nat) (b : Bool) (r : Nat) : Nat := if b then r * C / 79228162514264337593543950336 else r
def stN (C : Nat) (b : Bool) (r : Nat) : Nat := if b then r * C / 18446744073709551616 else r
def GP (h r : Nat) : Nat :=
  stP 38992368544603139932233054999993551 (h.testBit 10) (stP 55581415166113811149459800483533 (h.testBit 9) (stP 2098478828474011932436660412517 (h.testBit 8) (stP 407748233172238350107850275304 (h.testBit 7) (stP 179736315981702064433883588727 (h.testBit 6) (stP 119332217159966728226237229890 (h.testBit 5) (stP 97234110755111693312479820773 (h.testBit 4) (stP 87770609709833776024991924138 (h.testBit 3) (stP 83390072131320151908154831281 (h.testBit 2) (stP 81282483887344747381513967011 (h.testBit 1) (stP 80248749790819932309965073892 (h.testBit 0) (r)))))))))))
def GN (h r : Nat) : Nat :=
  stN 37481735321082 (h.testBit 10) (stN 26294789957452057 (h.testBit 9) (stN 696457651847595233 (h.testBit 8) (stN 3584323654723342297 (h.testBit 7) (stN 8131365268884726200 (h.testBit 6) (stN 12247334978882834399 (h.testBit 5) (stN 15030750278693429944 (h.testBit 4) (stN 16651378430235024244 (h.testBit 3) (stN 17526086738831147013 (h.testBit 2) (stN 17980523815641551639 (h.testBit 1) (stN 18212142134806087854 (h.testBit 0) (r)))))))))))

theorem stP_eq (C : Nat) (b : Bool) (r : Nat) : stP C b r = stepP C b r := by
  unfold stP stepP; norm_num
theorem stN_eq (C : Nat) (b : Bool) (r : Nat) : stN C b r = stepN C b r := by
  unfold stN stepN; norm_num

theorem tblP_spec : ∀ i < 256, tblP.getD i 0 = P7 i := by decide +kernel
theorem tblN_spec : ∀ i < 256, tblN.getD i 0 = N7 i := by decide +kernel

theorem tb_lo (a i : Nat) (hi : i < 8) : (a % 256).testBit i = a.testBit i := by
  rw [show (256:Nat) = 2^8 by norm_num, Nat.testBit_mod_two_pow]; simp [hi]
theorem tb_hi (a j : Nat) : (a / 256).testBit j = a.testBit (j + 8) := by
  rw [show (256:Nat) = 2^8 by norm_num, ← Nat.shiftRight_eq_div_pow, Nat.testBit_shiftRight]; ring_nf

theorem P7_mod (a : Nat) : P7 (a % 256) = P7 a := by
  simp only [P7, P6, P5, P4, P3, P2, P1, P0, tb_lo a _ (by norm_num : (0:Nat) < 8), tb_lo a 1 (by norm_num),
    tb_lo a 2 (by norm_num), tb_lo a 3 (by norm_num), tb_lo a 4 (by norm_num), tb_lo a 5 (by norm_num),
    tb_lo a 6 (by norm_num), tb_lo a 7 (by norm_num)]
theorem N7_mod (a : Nat) : N7 (a % 256) = N7 a := by
  simp only [N7, N6, N5, N4, N3, N2, N1, N0, tb_lo a _ (by norm_num : (0:Nat) < 8), tb_lo a 1 (by norm_num),
    tb_lo a 2 (by norm_num), tb_lo a 3 (by norm_num), tb_lo a 4 (by norm_num), tb_lo a 5 (by norm_num),
    tb_lo a 6 (by norm_num), tb_lo a 7 (by norm_num)]

theorem P18_split (a : Nat) : P18 a = GP (a / 256) (P7 (a % 256)) := by
  rw [P7_mod]
  simp only [GP, stP_eq, tb_hi]
  rfl
theorem N18_split (a : Nat) : N18 a = GN (a / 256) (N7 (a % 256)) := by
  rw [N7_mod]
  simp only [GN, stN_eq, tb_hi]
  rfl


def okB (t : Int) : Bool := if 0 ≤ t then decide (P18 t.toNat < 2^128) else true

def force {α : Sort _} (x : Nat) (f : Nat → α) : α := Nat.casesOn (motive := fun _ => α) x (f 0) (fun k => f (k+1))
def F (t : Int) : Nat := if 0 ≤ t then P18 t.toNat / 2^32 else N18 t.natAbs

theorem force_eq {α : Sort _} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

theorem F_pos (a : Nat) : F (a : Int) = P18 a / 2^32 := by simp [F]
theorem F_neg (a : Nat) (h : 0 < a) : F (-(a : Int)) = N18 a := by
  unfold F; rw [if_neg (by omega)]; congr 1; omega

def tblNr : List Nat := tblN.reverse
theorem tblNr_spec : ∀ i < 256, tblNr.getD i 0 = N7 (255 - i) := by decide +kernel
theorem tblP_len : tblP.length = 256 := by decide +kernel
theorem tblNr_len : tblNr.length = 256 := by decide +kernel

theorem dt_getD (l : List Nat) (b n k : Nat) (hk : k < n) :
    ((l.drop b).take n).getD k 0 = l.getD (b + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk, List.getElem?_drop]

theorem blockP (h : Nat) : ∀ k < tblP.length, GP h (tblP.getD k 0) = P18 (256*h + k) := by
  intro k hk; rw [tblP_len] at hk
  rw [tblP_spec k hk, P18_split]; congr 2 <;> omega
theorem blockN (h : Nat) : ∀ k < tblNr.length, GN h (tblNr.getD k 0) = N18 (256*h + 255 - k) := by
  intro k hk; rw [tblNr_len] at hk
  rw [tblNr_spec k hk, N18_split]; congr 2 <;> omega

/-- start values of a walk, read from the tables -/
theorem stvP (a v : Nat) (hv : GP (a / 256) (tblP.getD (a % 256) 0) / 4294967296 = v) : F (a : Int) = v := by
  rw [F_pos, P18_split, ← tblP_spec (a % 256) (Nat.mod_lt _ (by norm_num))]; rw [← hv]; norm_num
theorem stvN (a v : Nat) (ha : 0 < a) (hv : GN (a / 256) (tblN.getD (a % 256) 0) = v) : F (-(a : Int)) = v := by
  rw [F_neg a ha, N18_split, ← tblN_spec (a % 256) (Nat.mod_lt _ (by norm_num))]; exact hv

def GoodT (t : Int) : Prop := okB t = true ∧ F (t - 1) < F t

def IG (s e : Int) : Prop := ∀ t : Int, s ≤ t → t < e → GoodT t

theorem IG_app {s e f : Int} (h1 : IG s e) (h2 : IG e f) : IG s f := by
  intro t ht1 ht2
  by_cases h : t < e
  · exact h1 t ht1 h
  · exact h2 t (by omega) ht2

theorem IG_eq {s e s' e' : Int} (h : IG s e) (h1 : s = s') (h2 : e = e') : IG s' e' := by subst h1 h2; exact h

theorem ne_of_blt {x : Nat} (h : Nat.blt 0 x = true) : x ≠ 0 := by simp [Nat.blt_eq] at h; omega

/-- positive walker over one block: each price fits in 128 bits and is above the previous one; 0 on failure -/
def sP (h v : Nat) : List Nat → Nat
  | [] => v
  | x :: xs => force (GP h x) (fun g => force (g / 4294967296) (fun f =>
      if Nat.blt g 340282366920938463463374607431768211456 && Nat.blt v f then sP h f xs else 0))
/-- negative walker over one block: each price is above the previous one; 0 on failure -/
def sN (h v : Nat) : List Nat → Nat
  | [] => v
  | x :: xs => force (GN h x) (fun f => if Nat.blt v f then sN h f xs else 0)

theorem sP_nil (h v : Nat) : sP h v [] = v := rfl
theorem sP_cons (h v x : Nat) (xs : List Nat) : sP h v (x :: xs) = force (GP h x) (fun g => force (g / 4294967296)
    (fun f => if Nat.blt g 340282366920938463463374607431768211456 && Nat.blt v f then sP h f xs else 0)) := rfl
theorem sN_nil (h v : Nat) : sN h v [] = v := rfl
theorem sN_cons (h v x : Nat) (xs : List Nat) :
    sN h v (x :: xs) = force (GN h x) (fun f => if Nat.blt v f then sN h f xs else 0) := rfl

theorem sP_sound (h : Nat) : ∀ (L : List Nat) (a v : Nat),
    v = F ((a : Int) - 1) → (∀ k < L.length, GP h (L.getD k 0) = P18 (a + k)) →
    sP h v L ≠ 0 →
    (∀ k < L.length, GoodT ((a : Int) + k)) ∧ sP h v L = F ((a : Int) + L.length - 1) := by
  intro L
  induction L with
  | nil => intro a v hv _ _; exact ⟨fun k hk => absurd hk (by simp), by rw [sP_nil]; simpa using hv⟩
  | cons x xs ih =>
    intro a v hv hG hne
    have hx : GP h x = P18 a := by simpa using hG 0 (by simp)
    simp only [sP_cons, force_eq, hx] at hne ⊢
    split at hne
    · rename_i hc
      have hc' := hc
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨hg, hv1⟩ := hc
      have hF : F (a : Int) = P18 a / 4294967296 := by rw [F_pos]; norm_num
      obtain ⟨hgood, hres⟩ := ih (a+1) (P18 a / 4294967296) (by push_cast; simp [hF])
        (fun k hk => by have := hG (k+1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 k] using this) hne
      refine ⟨?_, ?_⟩
      · intro k hk
        rcases k with _ | k
        · refine ⟨?_, ?_⟩
          · simp [okB]; omega
          · simp only [Nat.cast_zero, add_zero]; rw [hF, ← hv]; exact hv1
        · have := hgood k (by simp at hk; omega)
          push_cast at this ⊢; rw [show (a : Int) + (k + 1) = a + 1 + k by ring]; exact this
      · rw [if_pos hc', hres]; simp only [List.length_cons]; push_cast; ring_nf
    · exact absurd rfl hne

theorem sN_sound (h : Nat) : ∀ (L : List Nat) (a v : Nat), L.length ≤ a →
    v = F (-(a : Int) - 1) → (∀ k < L.length, GN h (L.getD k 0) = N18 (a - k)) →
    sN h v L ≠ 0 →
    (∀ k < L.length, GoodT (-(a : Int) + k)) ∧ sN h v L = F (-(a : Int) + L.length - 1) := by
  intro L
  induction L with
  | nil => intro a v _ hv _ _; exact ⟨fun k hk => absurd hk (by simp), by rw [sN_nil]; simpa using hv⟩
  | cons x xs ih =>
    intro a v hla hv hG hne
    have ha : 1 ≤ a := by simp at hla; omega
    have hx : GN h x = N18 a := by simpa using hG 0 (by simp)
    simp only [sN_cons, hx, force_eq] at hne ⊢
    split at hne
    · rename_i hc
      have hc' := hc
      simp only [Nat.blt_eq] at hc
      have hF : F (-(a : Int)) = N18 a := F_neg a (by omega)
      have hcast : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
      obtain ⟨hgood, hres⟩ := ih (a-1) (N18 a) (by simp at hla; omega) (by rw [hcast]; simp [hF])
        (fun k hk => by have := hG (k+1) (by simp; omega); simpa [Nat.sub_sub, Nat.add_comm 1 k] using this) hne
      refine ⟨?_, ?_⟩
      · intro k hk
        rcases k with _ | k
        · refine ⟨?_, ?_⟩
          · simp [okB]; omega
          · simp only [Nat.cast_zero, add_zero]; rw [hF, ← hv]; exact hc
        · have := hgood k (by simp at hk; omega)
          rw [hcast] at this
          push_cast; rw [show -(a : Int) + (k + 1) = -((a : Int) - 1) + k by ring]; exact this
      · rw [if_pos hc', hres, hcast]; simp only [List.length_cons]; push_cast; ring_nf
    · exact absurd rfl hne

/-- k full positive blocks starting at block h -/
def dP (h v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => force (sP h v tblP) (fun r => if Nat.blt 0 r then dP (h+1) r k else 0)
/-- k full negative blocks, block h first, then h-1, ... -/
def dN (h v : Nat) : Nat → Nat
  | 0 => v
  | k+1 => force (sN h v tblNr) (fun r => if Nat.blt 0 r then dN (h-1) r k else 0)

theorem dP_succ (h v k : Nat) :
    dP h v (k+1) = force (sP h v tblP) (fun r => if Nat.blt 0 r then dP (h+1) r k else 0) := rfl
theorem dN_succ (h v k : Nat) :
    dN h v (k+1) = force (sN h v tblNr) (fun r => if Nat.blt 0 r then dN (h-1) r k else 0) := rfl

theorem dP_sound : ∀ (k h v : Nat), v = F ((256*h : Nat) - 1) → dP h v k ≠ 0 →
    IG ((256*h : Nat) : Int) ((256*h : Nat) + 256*k) := by
  intro k
  induction k with
  | zero => intro h v _ _ t h1 h2; omega
  | succ k ih =>
    intro h v hv hne
    simp only [dP_succ, force_eq] at hne
    split at hne
    · rename_i hc
      have hr := ne_of_blt hc
      obtain ⟨hg, hres⟩ := sP_sound h tblP (256*h) v hv (blockP h) hr
      simp only [tblP_len] at hres
      have IH := ih (h+1) _ (by rw [hres]; push_cast; ring_nf) hne
      intro t h1 h2
      by_cases hlt : t < ((256*h : Nat) : Int) + 256
      · have := hg (t - (256*h : Nat)).toNat (by rw [tblP_len]; omega)
        rwa [show ((256*h : Nat) : Int) + ((t - (256*h : Nat)).toNat : Nat) = t by omega] at this
      · exact IH t (by push_cast at h1 ⊢; omega) (by push_cast at h2 ⊢; omega)
    · exact absurd rfl hne

theorem dN_sound : ∀ (k h v : Nat), k ≤ h → v = F (-((256*h+255 : Nat) : Int) - 1) → dN h v k ≠ 0 →
    IG (-((256*h+255 : Nat) : Int)) (-((256*h+255 : Nat) : Int) + 256*k) := by
  intro k
  induction k with
  | zero => intro h v _ _ _ t h1 h2; omega
  | succ k ih =>
    intro h v hk hv hne
    simp only [dN_succ, force_eq] at hne
    split at hne
    · rename_i hc
      have hr := ne_of_blt hc
      obtain ⟨hg, hres⟩ := sN_sound h tblNr (256*h+255) v (by rw [tblNr_len]; omega) hv
        (fun j hj => by rw [blockN h j hj]) hr
      simp only [tblNr_len] at hres
      have IH := ih (h-1) _ (by omega) (by rw [hres]; exact congrArg F (by push_cast; omega)) hne
      intro t h1 h2
      by_cases hlt : t < -((256*h+255 : Nat) : Int) + 256
      · have := hg (t + (256*h+255 : Nat)).toNat (by rw [tblNr_len]; omega)
        rwa [show -((256*h+255 : Nat) : Int) + ((t + (256*h+255 : Nat)).toNat : Nat) = t by omega] at this
      · have h3 : ((256*(h-1)+255 : Nat) : Int) = ((256*h+255 : Nat) : Int) - 256 := by omega
        rw [h3] at IH
        exact IH t (by omega) (by push_cast at h2 ⊢; omega)
    · exact absurd rfl hne

theorem pieceP (h b n : Nat) (hb : b + n ≤ 256) (v : Nat) (hv : v = F ((256*h+b : Nat) - 1))
    (hc : Nat.blt 0 (sP h v ((tblP.drop b).take n)) = true) :
    IG ((256*h+b : Nat) : Int) ((256*h+b : Nat) + n) := by
  have hlen : ((tblP.drop b).take n).length = n := by
    simp only [List.length_take, List.length_drop, tblP_len]; omega
  obtain ⟨hg, _⟩ := sP_sound h _ _ _ hv (fun k hk => by
    rw [hlen] at hk
    rw [dt_getD _ _ _ _ hk, (tblP_spec (b+k) (by omega)), P18_split]
    congr 2 <;> omega) (ne_of_blt hc)
  intro t ht1 ht2
  have := hg (t - (256*h+b : Nat)).toNat (by rw [hlen]; omega)
  rwa [show ((256*h+b : Nat) : Int) + ((t - (256*h+b : Nat)).toNat : Nat) = t by omega] at this

theorem pieceN (h b n : Nat) (hb : n ≤ b + 1) (hb2 : b < 256) (hpos : n ≤ 256*h+b) (v : Nat)
    (hv : v = F (-((256*h+b : Nat) : Int) - 1))
    (hc : Nat.blt 0 (sN h v ((tblNr.drop (255-b)).take n)) = true) :
    IG (-((256*h+b : Nat) : Int)) (-((256*h+b : Nat) : Int) + n) := by
  have hlen : ((tblNr.drop (255-b)).take n).length = n := by
    simp only [List.length_take, List.length_drop, tblNr_len]; omega
  obtain ⟨hg, _⟩ := sN_sound h _ _ _ (by have := hlen; omega) hv (fun k hk => by
    rw [hlen] at hk
    rw [dt_getD _ _ _ _ hk, (tblNr_spec (255-b+k) (by omega)), N18_split]
    congr 2 <;> omega) (ne_of_blt hc)
  intro t ht1 ht2
  have := hg (t + (256*h+b : Nat)).toNat (by rw [hlen]; omega)
  rwa [show -((256*h+b : Nat) : Int) + ((t + (256*h+b : Nat)).toNat : Nat) = t by omega] at this

namespace CH
theorem sNt : IG (-443636) (-443391) := IG_eq (pieceN 1732 244 245 (by norm_num) (by norm_num) (by norm_num) 4294833280 (by rw [← stvN 443637 4294833280 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (by decide +kernel)) (by norm_num) (by norm_num)
theorem sN0 : IG (-443391) (-435199) := IG_eq (dN_sound 32 1731 4347765891 (by norm_num) (by rw [← stvN 443392 4347765891 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN1 : IG (-435199) (-427007) := IG_eq (dN_sound 32 1699 6548536871 (by norm_num) (by rw [← stvN 435200 6548536871 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN2 : IG (-427007) (-418815) := IG_eq (dN_sound 32 1667 9863303644 (by norm_num) (by rw [← stvN 427008 9863303644 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN3 : IG (-418815) (-410623) := IG_eq (dN_sound 32 1635 14855953427 (by norm_num) (by rw [← stvN 418816 14855953427 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN4 : IG (-410623) (-402431) := IG_eq (dN_sound 32 1603 22375804312 (by norm_num) (by rw [← stvN 410624 22375804312 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN5 : IG (-402431) (-394239) := IG_eq (dN_sound 32 1571 33702085908 (by norm_num) (by rw [← stvN 402432 33702085908 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN6 : IG (-394239) (-386047) := IG_eq (dN_sound 32 1539 50761553804 (by norm_num) (by rw [← stvN 394240 50761553804 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN7 : IG (-386047) (-377855) := IG_eq (dN_sound 32 1507 76456257090 (by norm_num) (by rw [← stvN 386048 76456257090 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN8 : IG (-377855) (-369663) := IG_eq (dN_sound 32 1475 115157216636 (by norm_num) (by rw [← stvN 377856 115157216636 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN9 : IG (-369663) (-361471) := IG_eq (dN_sound 32 1443 173447995600 (by norm_num) (by rw [← stvN 369664 173447995600 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN10 : IG (-361471) (-353279) := IG_eq (dN_sound 32 1411 261244653670 (by norm_num) (by rw [← stvN 361472 261244653670 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN11 : IG (-353279) (-345087) := IG_eq (dN_sound 32 1379 393482604598 (by norm_num) (by rw [← stvN 353280 393482604598 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN12 : IG (-345087) (-336895) := IG_eq (dN_sound 32 1347 592657334595 (by norm_num) (by rw [← stvN 345088 592657334595 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN13 : IG (-336895) (-328703) := IG_eq (dN_sound 32 1315 892651192568 (by norm_num) (by rw [← stvN 336896 892651192568 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN14 : IG (-328703) (-320511) := IG_eq (dN_sound 32 1283 1344497241628 (by norm_num) (by rw [← stvN 328704 1344497241628 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN15 : IG (-320511) (-312319) := IG_eq (dN_sound 32 1251 2025060681927 (by norm_num) (by rw [← stvN 320512 2025060681927 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN16 : IG (-312319) (-304127) := IG_eq (dN_sound 32 1219 3050114673735 (by norm_num) (by rw [← stvN 312320 3050114673735 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN17 : IG (-304127) (-295935) := IG_eq (dN_sound 32 1187 4594034937304 (by norm_num) (by rw [← stvN 304128 4594034937304 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN18 : IG (-295935) (-287743) := IG_eq (dN_sound 32 1155 6919463450641 (by norm_num) (by rw [← stvN 295936 6919463450641 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN19 : IG (-287743) (-279551) := IG_eq (dN_sound 32 1123 10421987446366 (by norm_num) (by rw [← stvN 287744 10421987446366 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN20 : IG (-279551) (-271359) := IG_eq (dN_sound 32 1091 15697434216833 (by norm_num) (by rw [← stvN 279552 15697434216833 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN21 : IG (-271359) (-263167) := IG_eq (dN_sound 32 1059 23643229495322 (by norm_num) (by rw [← stvN 271360 23643229495322 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN22 : IG (-263167) (-254975) := IG_eq (dN_sound 32 1027 35611061861882 (by norm_num) (by rw [← stvN 263168 35611061861882 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN23 : IG (-254975) (-246783) := IG_eq (dN_sound 32 995 53636823479708 (by norm_num) (by rw [← stvN 254976 53636823479708 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN24 : IG (-246783) (-238591) := IG_eq (dN_sound 32 963 80786943229927 (by norm_num) (by rw [← stvN 246784 80786943229927 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN25 : IG (-238591) (-230399) := IG_eq (dN_sound 32 931 121680028253437 (by norm_num) (by rw [← stvN 238592 121680028253437 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN26 : IG (-230399) (-222207) := IG_eq (dN_sound 32 899 183272552268971 (by norm_num) (by rw [← stvN 230400 183272552268971 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN27 : IG (-222207) (-214015) := IG_eq (dN_sound 32 867 276042247008880 (by norm_num) (by rw [← stvN 222208 276042247008880 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN28 : IG (-214015) (-205823) := IG_eq (dN_sound 32 835 415770507860235 (by norm_num) (by rw [← stvN 214016 415770507860235 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN29 : IG (-205823) (-197631) := IG_eq (dN_sound 32 803 626227025317601 (by norm_num) (by rw [← stvN 205824 626227025317601 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN30 : IG (-197631) (-189439) := IG_eq (dN_sound 32 771 943213334818735 (by norm_num) (by rw [← stvN 197632 943213334818735 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN31 : IG (-189439) (-181247) := IG_eq (dN_sound 32 739 1420653148159293 (by norm_num) (by rw [← stvN 189440 1420653148159293 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN32 : IG (-181247) (-173055) := IG_eq (dN_sound 32 707 2139765515256180 (by norm_num) (by rw [← stvN 181248 2139765515256180 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN33 : IG (-173055) (-164863) := IG_eq (dN_sound 32 675 3222881296685207 (by norm_num) (by rw [← stvN 173056 3222881296685207 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN34 : IG (-164863) (-156671) := IG_eq (dN_sound 32 643 4854253318163117 (by norm_num) (by rw [← stvN 164864 4854253318163117 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN35 : IG (-156671) (-148479) := IG_eq (dN_sound 32 611 7311400299208478 (by norm_num) (by rw [← stvN 156672 7311400299208478 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN36 : IG (-148479) (-140287) := IG_eq (dN_sound 32 579 11012316587444627 (by norm_num) (by rw [← stvN 148480 11012316587444627 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN37 : IG (-140287) (-132095) := IG_eq (dN_sound 32 547 16586578720800819 (by norm_num) (by rw [← stvN 140288 16586578720800819 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN38 : IG (-132095) (-123903) := IG_eq (dN_sound 32 515 24982445017516700 (by norm_num) (by rw [← stvN 132096 24982445017516700 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN39 : IG (-123903) (-115711) := IG_eq (dN_sound 32 483 37628167300743481 (by norm_num) (by rw [← stvN 123904 37628167300743481 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN40 : IG (-115711) (-107519) := IG_eq (dN_sound 32 451 56674956090966384 (by norm_num) (by rw [← stvN 115712 56674956090966384 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN41 : IG (-107519) (-99327) := IG_eq (dN_sound 32 419 85362930972444727 (by norm_num) (by rw [← stvN 107520 85362930972444727 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN42 : IG (-99327) (-91135) := IG_eq (dN_sound 32 387 128572309302024078 (by norm_num) (by rw [← stvN 99328 128572309302024078 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN43 : IG (-91135) (-82943) := IG_eq (dN_sound 32 355 193653598007213750 (by norm_num) (by rw [← stvN 91136 193653598007213750 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN44 : IG (-82943) (-74751) := IG_eq (dN_sound 32 323 291678015466345538 (by norm_num) (by rw [← stvN 82944 291678015466345538 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN45 : IG (-74751) (-66559) := IG_eq (dN_sound 32 291 439320857354876289 (by norm_num) (by rw [← stvN 74752 439320857354876289 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN46 : IG (-66559) (-58367) := IG_eq (dN_sound 32 259 661698192777551507 (by norm_num) (by rw [← stvN 66560 661698192777551507 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN47 : IG (-58367) (-50175) := IG_eq (dN_sound 32 227 996639451541892097 (by norm_num) (by rw [← stvN 58368 996639451541892097 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN48 : IG (-50175) (-41983) := IG_eq (dN_sound 32 195 1501122728173516372 (by norm_num) (by rw [← stvN 50176 1501122728173516372 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN49 : IG (-41983) (-33791) := IG_eq (dN_sound 32 163 2260967536006057905 (by norm_num) (by rw [← stvN 41984 2260967536006057905 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN50 : IG (-33791) (-25599) := IG_eq (dN_sound 32 131 3405433881540967659 (by norm_num) (by rw [← stvN 33792 3405433881540967659 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN51 : IG (-25599) (-17407) := IG_eq (dN_sound 32 99 5129211161533506014 (by norm_num) (by rw [← stvN 25600 5129211161533506014 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN52 : IG (-17407) (-9215) := IG_eq (dN_sound 32 67 7725537495297102788 (by norm_num) (by rw [← stvN 17408 7725537495297102788 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN53 : IG (-9215) (-1023) := IG_eq (dN_sound 32 35 11636083544159922710 (by norm_num) (by rw [← stvN 9216 11636083544159922710 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN54 : IG (-1023) (-255) := IG_eq (dN_sound 3 3 17526086738831147013 (by norm_num) (by rw [← stvN 1024 17526086738831147013 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sNb : IG (-255) 0 := IG_eq (pieceN 0 255 255 (by norm_num) (by norm_num) (by norm_num) 18212142134806087854 (by rw [← stvN 256 18212142134806087854 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (by decide +kernel)) (by norm_num) (by norm_num)
theorem sP0 : IG (0) (8192) := IG_eq (dP_sound 32 0 18445821805675392311 (by rw [← stvN 1 18445821805675392311 (by norm_num) (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP1 : IG (8192) (16384) := IG_eq (dP_sound 32 32 27782807824333956508 (by rw [← stvP 8191 27782807824333956508 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP2 : IG (16384) (24576) := IG_eq (dP_sound 32 64 41846029888805468002 (by rw [← stvP 16383 41846029888805468002 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP3 : IG (24576) (32768) := IG_eq (dP_sound 32 96 63027834642439702648 (by rw [← stvP 24575 63027834642439702648 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP4 : IG (32768) (40960) := IG_eq (dP_sound 32 128 94931537120022858123 (by rw [← stvP 32767 94931537120022858123 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP5 : IG (40960) (49152) := IG_eq (dP_sound 32 160 142984393976023771633 (by rw [← stvP 40959 142984393976023771633 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP6 : IG (49152) (57344) := IG_eq (dP_sound 32 192 215360854157902845182 (by rw [← stvP 49151 215360854157902845182 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP7 : IG (57344) (65536) := IG_eq (dP_sound 32 224 324373144606248034250 (by rw [← stvP 57343 324373144606248034250 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP8 : IG (65536) (73728) := IG_eq (dP_sound 32 256 488565748650866588893 (by rw [← stvP 65535 488565748650866588893 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP9 : IG (73728) (81920) := IG_eq (dP_sound 32 288 735870076558070296809 (by rw [← stvP 73727 735870076558070296809 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP10 : IG (81920) (90112) := IG_eq (dP_sound 32 320 1108355980886708339619 (by rw [← stvP 81919 1108355980886708339619 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP11 : IG (90112) (98304) := IG_eq (dP_sound 32 352 1669388414478347797763 (by rw [← stvP 90111 1669388414478347797763 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP12 : IG (98304) (106496) := IG_eq (dP_sound 32 384 2514406676603113171084 (by rw [← stvP 98303 2514406676603113171084 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP13 : IG (106496) (114688) := IG_eq (dP_sound 32 416 3787159944632713213850 (by rw [← stvP 106495 3787159944632713213850 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP14 : IG (114688) (122880) := IG_eq (dP_sound 32 448 5704160977494239201564 (by rw [← stvP 114687 5704160977494239201564 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP15 : IG (122880) (131072) := IG_eq (dP_sound 32 480 8591517900711105419361 (by rw [← stvP 122879 8591517900711105419361 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP16 : IG (131072) (139264) := IG_eq (dP_sound 32 512 12940409664010732588185 (by rw [← stvP 131071 12940409664010732588185 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP17 : IG (139264) (147456) := IG_eq (dP_sound 32 544 19490642306473278685804 (by rw [← stvP 139263 19490642306473278685804 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP18 : IG (147456) (155648) := IG_eq (dP_sound 32 576 29356500094073910268000 (by rw [← stvP 147455 29356500094073910268000 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP19 : IG (155648) (163840) := IG_eq (dP_sound 32 608 44216300531416405226412 (by rw [← stvP 155647 44216300531416405226412 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP20 : IG (163840) (172032) := IG_eq (dP_sound 32 640 66597899150764222250006 (by rw [← stvP 163839 66597899150764222250006 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP21 : IG (172032) (180224) := IG_eq (dP_sound 32 672 100308712352450715775386 (by rw [← stvP 172031 100308712352450715775386 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP22 : IG (180224) (188416) := IG_eq (dP_sound 32 704 151083411070200966026853 (by rw [← stvP 180223 151083411070200966026853 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP23 : IG (188416) (196608) := IG_eq (dP_sound 32 736 227559466822820203766789 (by rw [← stvP 188415 227559466822820203766789 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP24 : IG (196608) (204800) := IG_eq (dP_sound 32 768 342746503893965389540440 (by rw [← stvP 196607 342746503893965389540440 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP25 : IG (204800) (212992) := IG_eq (dP_sound 32 800 516239414565877965497017 (by rw [← stvP 204799 516239414565877965497017 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP26 : IG (212992) (221184) := IG_eq (dP_sound 32 832 777551718612913433313631 (by rw [← stvP 212991 777551718612913433313631 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP27 : IG (221184) (229376) := IG_eq (dP_sound 32 864 1171136217148997326678548 (by rw [← stvP 221183 1171136217148997326678548 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP28 : IG (229376) (237568) := IG_eq (dP_sound 32 896 1763947022797159576355139 (by rw [← stvP 229375 1763947022797159576355139 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP29 : IG (237568) (245760) := IG_eq (dP_sound 32 928 2656829371061199563643207 (by rw [← stvP 237567 2656829371061199563643207 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP30 : IG (245760) (253952) := IG_eq (dP_sound 32 960 4001674775776500541859252 (by rw [← stvP 245759 4001674775776500541859252 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP31 : IG (253952) (262144) := IG_eq (dP_sound 32 992 6027259855490749998467517 (by rw [← stvP 253951 6027259855490749998467517 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP32 : IG (262144) (270336) := IG_eq (dP_sound 32 1024 9078164368957539035107395 (by rw [← stvP 262143 9078164368957539035107395 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP33 : IG (270336) (278528) := IG_eq (dP_sound 32 1056 13673388950491834621153787 (by rw [← stvP 270335 13673388950491834621153787 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP34 : IG (278528) (286720) := IG_eq (dP_sound 32 1088 20594644224634292156851236 (by rw [← stvP 278527 20594644224634292156851236 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP35 : IG (286720) (294912) := IG_eq (dP_sound 32 1120 31019330487487246102693110 (by rw [← stvP 286719 31019330487487246102693110 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP36 : IG (294912) (303104) := IG_eq (dP_sound 32 1152 46720829619431890272207961 (by rw [← stvP 294911 46720829619431890272207961 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP37 : IG (303104) (311296) := IG_eq (dP_sound 32 1184 70370181626212370805444445 (by rw [← stvP 303103 70370181626212370805444445 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP38 : IG (311296) (319488) := IG_eq (dP_sound 32 1216 105990465118935346560861992 (by rw [← stvP 311295 105990465118935346560861992 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP39 : IG (319488) (327680) := IG_eq (dP_sound 32 1248 159641178074545094430756445 (by rw [← stvP 319487 159641178074545094430756445 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP40 : IG (327680) (335872) := IG_eq (dP_sound 32 1280 240449041415477583881479179 (by rw [← stvP 327679 240449041415477583881479179 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP41 : IG (335872) (344064) := IG_eq (dP_sound 32 1312 362160579212368125965192037 (by rw [← stvP 335871 362160579212368125965192037 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP42 : IG (344064) (352256) := IG_eq (dP_sound 32 1344 545480590662048055762418721 (by rw [← stvP 344063 545480590662048055762418721 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP43 : IG (352256) (360448) := IG_eq (dP_sound 32 1376 821594319945397432499497152 (by rw [← stvP 352255 821594319945397432499497152 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP44 : IG (360448) (368640) := IG_eq (dP_sound 32 1408 1237472493287568349830402928 (by rw [← stvP 360447 1237472493287568349830402928 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP45 : IG (368640) (376832) := IG_eq (dP_sound 32 1440 1863861682667332130493780743 (by rw [← stvP 368639 1863861682667332130493780743 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP46 : IG (376832) (385024) := IG_eq (dP_sound 32 1472 2807319266455971664117672241 (by rw [← stvP 376831 2807319266455971664117672241 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP47 : IG (385024) (393216) := IG_eq (dP_sound 32 1504 4228340298587235772763864059 (by rw [← stvP 385023 4228340298587235772763864059 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP48 : IG (393216) (401408) := IG_eq (dP_sound 32 1536 6368659914918585433720006399 (by rw [← stvP 393215 6368659914918585433720006399 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP49 : IG (401408) (409600) := IG_eq (dP_sound 32 1568 9592375789962451514544025316 (by rw [← stvP 401407 9592375789962451514544025316 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP50 : IG (409600) (417792) := IG_eq (dP_sound 32 1600 14447886136974552851096588659 (by rw [← stvP 409599 14447886136974552851096588659 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP51 : IG (417792) (425984) := IG_eq (dP_sound 32 1632 21761179753342270496133088593 (by rw [← stvP 417791 21761179753342270496133088593 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP52 : IG (425984) (434176) := IG_eq (dP_sound 32 1664 32776348025430706313354411585 (by rw [← stvP 425983 32776348025430706313354411585 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP53 : IG (434176) (442368) := IG_eq (dP_sound 32 1696 49367221908966436041176939195 (by rw [← stvP 434175 49367221908966436041176939195 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP54 : IG (442368) (443392) := IG_eq (dP_sound 4 1728 74356136233304778870706748874 (by rw [← stvP 442367 74356136233304778870706748874 (by decide +kernel)]; exact congrArg F (by omega)) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sPt : IG 443392 443637 := IG_eq (pieceP 1732 0 245 (by norm_num) 78262114974396840071279020811 (by rw [← stvP 443391 78262114974396840071279020811 (by decide +kernel)]; exact congrArg F (by omega)) (by decide +kernel)) (by norm_num) (by norm_num)
theorem T112 : IG (443392) 443637 := sPt
theorem T111 : IG (442368) 443637 := IG_app sP54 T112
theorem T110 : IG (434176) 443637 := IG_app sP53 T111
theorem T109 : IG (425984) 443637 := IG_app sP52 T110
theorem T108 : IG (417792) 443637 := IG_app sP51 T109
theorem T107 : IG (409600) 443637 := IG_app sP50 T108
theorem T106 : IG (401408) 443637 := IG_app sP49 T107
theorem T105 : IG (393216) 443637 := IG_app sP48 T106
theorem T104 : IG (385024) 443637 := IG_app sP47 T105
theorem T103 : IG (376832) 443637 := IG_app sP46 T104
theorem T102 : IG (368640) 443637 := IG_app sP45 T103
theorem T101 : IG (360448) 443637 := IG_app sP44 T102
theorem T100 : IG (352256) 443637 := IG_app sP43 T101
theorem T99 : IG (344064) 443637 := IG_app sP42 T100
theorem T98 : IG (335872) 443637 := IG_app sP41 T99
theorem T97 : IG (327680) 443637 := IG_app sP40 T98
theorem T96 : IG (319488) 443637 := IG_app sP39 T97
theorem T95 : IG (311296) 443637 := IG_app sP38 T96
theorem T94 : IG (303104) 443637 := IG_app sP37 T95
theorem T93 : IG (294912) 443637 := IG_app sP36 T94
theorem T92 : IG (286720) 443637 := IG_app sP35 T93
theorem T91 : IG (278528) 443637 := IG_app sP34 T92
theorem T90 : IG (270336) 443637 := IG_app sP33 T91
theorem T89 : IG (262144) 443637 := IG_app sP32 T90
theorem T88 : IG (253952) 443637 := IG_app sP31 T89
theorem T87 : IG (245760) 443637 := IG_app sP30 T88
theorem T86 : IG (237568) 443637 := IG_app sP29 T87
theorem T85 : IG (229376) 443637 := IG_app sP28 T86
theorem T84 : IG (221184) 443637 := IG_app sP27 T85
theorem T83 : IG (212992) 443637 := IG_app sP26 T84
theorem T82 : IG (204800) 443637 := IG_app sP25 T83
theorem T81 : IG (196608) 443637 := IG_app sP24 T82
theorem T80 : IG (188416) 443637 := IG_app sP23 T81
theorem T79 : IG (180224) 443637 := IG_app sP22 T80
theorem T78 : IG (172032) 443637 := IG_app sP21 T79
theorem T77 : IG (163840) 443637 := IG_app sP20 T78
theorem T76 : IG (155648) 443637 := IG_app sP19 T77
theorem T75 : IG (147456) 443637 := IG_app sP18 T76
theorem T74 : IG (139264) 443637 := IG_app sP17 T75
theorem T73 : IG (131072) 443637 := IG_app sP16 T74
theorem T72 : IG (122880) 443637 := IG_app sP15 T73
theorem T71 : IG (114688) 443637 := IG_app sP14 T72
theorem T70 : IG (106496) 443637 := IG_app sP13 T71
theorem T69 : IG (98304) 443637 := IG_app sP12 T70
theorem T68 : IG (90112) 443637 := IG_app sP11 T69
theorem T67 : IG (81920) 443637 := IG_app sP10 T68
theorem T66 : IG (73728) 443637 := IG_app sP9 T67
theorem T65 : IG (65536) 443637 := IG_app sP8 T66
theorem T64 : IG (57344) 443637 := IG_app sP7 T65
theorem T63 : IG (49152) 443637 := IG_app sP6 T64
theorem T62 : IG (40960) 443637 := IG_app sP5 T63
theorem T61 : IG (32768) 443637 := IG_app sP4 T62
theorem T60 : IG (24576) 443637 := IG_app sP3 T61
theorem T59 : IG (16384) 443637 := IG_app sP2 T60
theorem T58 : IG (8192) 443637 := IG_app sP1 T59
theorem T57 : IG (0) 443637 := IG_app sP0 T58
theorem T56 : IG (-255) 443637 := IG_app sNb T57
theorem T55 : IG (-1023) 443637 := IG_app sN54 T56
theorem T54 : IG (-9215) 443637 := IG_app sN53 T55
theorem T53 : IG (-17407) 443637 := IG_app sN52 T54
theorem T52 : IG (-25599) 443637 := IG_app sN51 T53
theorem T51 : IG (-33791) 443637 := IG_app sN50 T52
theorem T50 : IG (-41983) 443637 := IG_app sN49 T51
theorem T49 : IG (-50175) 443637 := IG_app sN48 T50
theorem T48 : IG (-58367) 443637 := IG_app sN47 T49
theorem T47 : IG (-66559) 443637 := IG_app sN46 T48
theorem T46 : IG (-74751) 443637 := IG_app sN45 T47
theorem T45 : IG (-82943) 443637 := IG_app sN44 T46
theorem T44 : IG (-91135) 443637 := IG_app sN43 T45
theorem T43 : IG (-99327) 443637 := IG_app sN42 T44
theorem T42 : IG (-107519) 443637 := IG_app sN41 T43
theorem T41 : IG (-115711) 443637 := IG_app sN40 T42
theorem T40 : IG (-123903) 443637 := IG_app sN39 T41
theorem T39 : IG (-132095) 443637 := IG_app sN38 T40
theorem T38 : IG (-140287) 443637 := IG_app sN37 T39
theorem T37 : IG (-148479) 443637 := IG_app sN36 T38
theorem T36 : IG (-156671) 443637 := IG_app sN35 T37
theorem T35 : IG (-164863) 443637 := IG_app sN34 T36
theorem T34 : IG (-173055) 443637 := IG_app sN33 T35
theorem T33 : IG (-181247) 443637 := IG_app sN32 T34
theorem T32 : IG (-189439) 443637 := IG_app sN31 T33
theorem T31 : IG (-197631) 443637 := IG_app sN30 T32
theorem T30 : IG (-205823) 443637 := IG_app sN29 T31
theorem T29 : IG (-214015) 443637 := IG_app sN28 T30
theorem T28 : IG (-222207) 443637 := IG_app sN27 T29
theorem T27 : IG (-230399) 443637 := IG_app sN26 T28
theorem T26 : IG (-238591) 443637 := IG_app sN25 T27
theorem T25 : IG (-246783) 443637 := IG_app sN24 T26
theorem T24 : IG (-254975) 443637 := IG_app sN23 T25
theorem T23 : IG (-263167) 443637 := IG_app sN22 T24
theorem T22 : IG (-271359) 443637 := IG_app sN21 T23
theorem T21 : IG (-279551) 443637 := IG_app sN20 T22
theorem T20 : IG (-287743) 443637 := IG_app sN19 T21
theorem T19 : IG (-295935) 443637 := IG_app sN18 T20
theorem T18 : IG (-304127) 443637 := IG_app sN17 T19
theorem T17 : IG (-312319) 443637 := IG_app sN16 T18
theorem T16 : IG (-320511) 443637 := IG_app sN15 T17
theorem T15 : IG (-328703) 443637 := IG_app sN14 T16
theorem T14 : IG (-336895) 443637 := IG_app sN13 T15
theorem T13 : IG (-345087) 443637 := IG_app sN12 T14
theorem T12 : IG (-353279) 443637 := IG_app sN11 T13
theorem T11 : IG (-361471) 443637 := IG_app sN10 T12
theorem T10 : IG (-369663) 443637 := IG_app sN9 T11
theorem T9 : IG (-377855) 443637 := IG_app sN8 T10
theorem T8 : IG (-386047) 443637 := IG_app sN7 T9
theorem T7 : IG (-394239) 443637 := IG_app sN6 T8
theorem T6 : IG (-402431) 443637 := IG_app sN5 T7
theorem T5 : IG (-410623) 443637 := IG_app sN4 T6
theorem T4 : IG (-418815) 443637 := IG_app sN3 T5
theorem T3 : IG (-427007) 443637 := IG_app sN2 T4
theorem T2 : IG (-435199) 443637 := IG_app sN1 T3
theorem T1 : IG (-443391) 443637 := IG_app sN0 T2
theorem T0 : IG (-443636) 443637 := IG_app sNt T1
end CH
theorem allGood : IG (-443636) 443637 := CH.T0


theorem all_ok (t : Int) (h1 : -443636 ≤ t) (h2 : t ≤ 443636) : okB t = true := (allGood t h1 (by omega)).1

theorem F_succ (t : Int) (h1 : -443636 ≤ t) (h2 : t < 443636) : F t < F (t + 1) := by
  have := (allGood (t+1) (by omega) (by omega)).2
  simpa using this

theorem F_strictMono (a b : Int) (ha : -443636 ≤ a) (hb : b ≤ 443636) (hab : a < b) : F a < F b := by
  obtain ⟨d, rfl⟩ : ∃ d : Nat, b = a + 1 + d := ⟨(b - a - 1).toNat, by omega⟩
  induction d with
  | zero => simpa using F_succ a ha (by omega)
  | succ d ih =>
    have h1 := ih (by omega) (by omega)
    have h2 := F_succ (a + 1 + d) (by omega) (by push_cast at hb ⊢; omega)
    push_cast at h2 ⊢
    rw [show a + 1 + (d + 1 : Int) = a + 1 + d + 1 by ring]
    exact lt_trans h1 h2

theorem sqrt_price_spec (t : Std.I32) (h1 : -443636 ≤ t.val) (h2 : t.val ≤ 443636) :
    math.tick_math.sqrt_price_from_tick_index t ⦃ r => r.val = F t.val ⦄ := by
  unfold math.tick_math.sqrt_price_from_tick_index
  have hok := all_ok t.val h1 h2
  split
  · rename_i hge
    have h0 : 0 ≤ t.val := by scalar_tac
    have hf : P18 t.val.toNat < 2^128 := by simpa [okB, h0] using hok
    apply WP.spec_mono (pos_spec t h0 hf)
    intro r hr; simp [F, h0, hr]
  · rename_i hlt
    have h0 : t.val < 0 := by scalar_tac
    apply WP.spec_mono (neg_spec t h0 (by omega))
    intro r hr; simp [F, show ¬ (0 ≤ t.val) by omega, hr]


theorem spec_exists {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ r, m = ok r ∧ p r := by
  cases m <;> simp_all

end OrcaPrep

theorem orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index_strictMono
    (t t' : Aeneas.Std.I32) (hlo : -443636 ≤ t.val) (hlt : t.val < t'.val) (hhi : t'.val ≤ 443636) :
    ∃ p p' : Aeneas.Std.U128,
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok p ∧
      orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok p' ∧
      p.val < p'.val := by
  have s1 := OrcaPrep.sqrt_price_spec t hlo (by omega)
  have s2 := OrcaPrep.sqrt_price_spec t' (by omega) hhi
  obtain ⟨p, hp, _⟩ := OrcaPrep.spec_exists s1
  obtain ⟨p', hp', _⟩ := OrcaPrep.spec_exists s2
  refine ⟨p, p', hp, hp', ?_⟩
  rw [hp, WP.spec_ok] at s1
  rw [hp', WP.spec_ok] at s2
  rw [s1, s2]
  exact OrcaPrep.F_strictMono t.val t'.val hlo hhi hlt
