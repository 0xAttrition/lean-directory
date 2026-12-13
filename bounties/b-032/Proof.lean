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
def frL : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, r => if 170141183460469231731687303715884105728 ≤ r * r then Nat.pow 2 (50+n) + frL n (r * r / 18446744073709551616)
      else frL n (r * r / 9223372036854775808)
def nrmL (m f : Nat) : Nat := if 64 ≤ m then f / Nat.pow 2 (m-63) else f * Nat.pow 2 (63-m)
def Lnat (m f : Nat) : Nat := m * 4294967296 + frL 14 (nrmL m f) / 4294967296
def tkP (a L : Nat) : Bool :=
  Nat.ble (a * 18446744073709551616 + 16367293375974553117786112) (L * 59543866431248 + 15793534762490258745) && Nat.blt (L * 59543866431248) (a * 18446744073709551616 + 16367293560441993854881628)
def tkN (a L : Nat) : Bool :=
  Nat.ble 16367293375974553117786112 (L * 59543866431248 + 15793534762490258745 + a * 18446744073709551616) && Nat.blt (L * 59543866431248 + a * 18446744073709551616) 16367293560441993854881628
def okF (m : Nat) (v f : Nat) : Bool := Nat.blt v f && Nat.ble (Nat.pow 2 m) f && Nat.blt f (Nat.pow 2 (m+1))
def tblNr : List Nat := tblN.reverse

end OrcaPrep

namespace B032
open OrcaPrep

/-- n remaining squaring steps from normalized r; the step with n+1 left adds weight 2^(50+n). -/
def fr : Nat → Nat → Nat
  | 0, _ => 0
  | n+1, r =>
    let r1 := r * r
    let b := r1 / 2^127
    b * 2^(50+n) + fr n (r1 / 2^(63+b))

theorem step_range (r : Nat) (h1 : 2^63 ≤ r) (h2 : r < 2^64) :
    let r1 := r * r; let b := r1 / 2^127
    (b = 0 ∨ b = 1) ∧ 2^63 ≤ r1 / 2^(63+b) ∧ r1 / 2^(63+b) < 2^64 := by
  intro r1 b
  have lo : 2^126 ≤ r1 := by have := Nat.mul_le_mul h1 h1; simp only [r1]; omega
  have hi : r1 < 2^128 := by have := Nat.mul_lt_mul'' h2 h2; simp only [r1]; omega
  have hb : b = 0 ∨ b = 1 := by
    have : b < 2 := Nat.div_lt_of_lt_mul (by omega)
    omega
  refine ⟨hb, ?_, ?_⟩
  · rcases hb with hb | hb <;> rw [hb]
    · apply (Nat.le_div_iff_mul_le (by norm_num)).mpr; norm_num; omega
    · have : 2^127 ≤ r1 := by
        by_contra hc; have : b = 0 := Nat.div_eq_of_lt (by omega); omega
      apply (Nat.le_div_iff_mul_le (by norm_num)).mpr; norm_num; omega
  · rcases hb with hb | hb <;> rw [hb]
    · have : r1 < 2^127 := by
        by_contra hc; have : 1 ≤ b := (Nat.le_div_iff_mul_le (by norm_num)).mpr (by omega); omega
      apply Nat.div_lt_of_lt_mul; norm_num; omega
    · apply Nat.div_lt_of_lt_mul; norm_num; omega

theorem fr_lt (n r : Nat) (h1 : 2^63 ≤ r) (h2 : r < 2^64) : fr n r + 2^50 ≤ 2^(50+n) := by
  induction n generalizing r with
  | zero => simp [fr]
  | succ n ih =>
    obtain ⟨hb, l, u⟩ := step_range r h1 h2
    have := ih _ l u
    simp only [fr]
    have e : (2:Nat)^(50 + (n+1)) = 2^(50+n) * 2 := by ring
    rw [e]
    generalize r * r / 2^127 = b at *
    generalize fr n (r * r / 2^(63+b)) = x at *
    rcases hb with hb | hb <;> subst hb <;> omega

theorem fr_mono (n r s : Nat) (h1 : 2^63 ≤ r) (h2 : s < 2^64) (hrs : r ≤ s) : fr n r ≤ fr n s := by
  induction n generalizing r s with
  | zero => simp [fr]
  | succ n ih =>
    have hs1 : 2^63 ≤ s := le_trans h1 hrs
    have hr2 : r < 2^64 := lt_of_le_of_lt hrs h2
    obtain ⟨hbr, lr, ur⟩ := step_range r h1 hr2
    obtain ⟨hbs, ls, us⟩ := step_range s hs1 h2
    have hsq : r * r ≤ s * s := Nat.mul_le_mul hrs hrs
    have hbb : r * r / 2^127 ≤ s * s / 2^127 := Nat.div_le_div_right hsq
    simp only [fr]
    generalize hbR : r * r / 2^127 = br at *
    generalize hbS : s * s / 2^127 = bs at *
    have hn := Nat.one_le_two_pow (n := 50 + n)
    rcases hbr with hbr | hbr <;> rcases hbs with hbs | hbs <;> subst hbr hbs
    · have := ih _ _ lr us (Nat.div_le_div_right hsq); omega
    · have := fr_lt n _ lr ur; have := Nat.zero_le (fr n (s * s / 2 ^ (63 + 1))); omega
    · omega
    · have := ih _ _ lr us (Nat.div_le_div_right hsq); omega

/-- normalized mantissa in [2^63, 2^64) -/
def nrm (p : Nat) : Nat := if 64 ≤ Nat.log2 p then p / 2^(Nat.log2 p - 63) else p * 2^(63 - Nat.log2 p)

def Lm (p : Nat) : Int := ((Nat.log2 p : Int) - 64) * 2^32 + ((fr 14 (nrm p) / 2^32 : Nat) : Int)

theorem log2_bounds (p : Nat) (h : p ≠ 0) : 2^(Nat.log2 p) ≤ p ∧ p < 2^(Nat.log2 p + 1) :=
  ⟨Nat.log2_self_le h, Nat.lt_log2_self⟩

theorem nrm_range (p : Nat) (h : p ≠ 0) : 2^63 ≤ nrm p ∧ nrm p < 2^64 := by
  obtain ⟨l, u⟩ := log2_bounds p h
  unfold nrm
  generalize Nat.log2 p = m at *
  split
  · constructor
    · apply (Nat.le_div_iff_mul_le (by positivity)).mpr
      rw [← pow_add, show 63 + (m - 63) = m by omega]; exact l
    · apply Nat.div_lt_of_lt_mul
      rw [← pow_add, show m - 63 + 64 = m + 1 by omega]; exact u
  · constructor
    · calc 2^63 = 2^m * 2^(63-m) := by rw [← pow_add]; congr 1; omega
        _ ≤ p * 2^(63-m) := Nat.mul_le_mul_right _ l
    · calc p * 2^(63-m) < 2^(m+1) * 2^(63-m) := Nat.mul_lt_mul_of_pos_right u (by positivity)
        _ = 2^64 := by rw [← pow_add]; congr 1; omega

theorem nrm_mono (p q : Nat) (hp : p ≠ 0) (hpq : p ≤ q) (hm : Nat.log2 p = Nat.log2 q) : nrm p ≤ nrm q := by
  unfold nrm; rw [hm]
  split
  · exact Nat.div_le_div_right hpq
  · exact Nat.mul_le_mul_right _ hpq

theorem Lm_mono (p q : Nat) (hp : p ≠ 0) (hpq : p ≤ q) : Lm p ≤ Lm q := by
  have hq : q ≠ 0 := by omega
  have hlog : Nat.log2 p ≤ Nat.log2 q := by
    rw [Nat.log2_eq_log_two, Nat.log2_eq_log_two]; exact Nat.log_mono_right hpq
  obtain ⟨lp, up⟩ := nrm_range p hp
  obtain ⟨lq, uq⟩ := nrm_range q hq
  have bp : fr 14 (nrm p) / 2^32 < 2^32 := by
    have := fr_lt 14 _ lp up; apply Nat.div_lt_of_lt_mul; norm_num at this ⊢; omega
  unfold Lm
  rcases lt_or_eq_of_le hlog with h | h
  · have : (Nat.log2 p : Int) + 1 ≤ Nat.log2 q := by exact_mod_cast h
    have : (0:Int) ≤ ((fr 14 (nrm q) / 2^32 : Nat) : Int) := by positivity
    have bp' : ((fr 14 (nrm p) / 2^32 : Nat) : Int) < 2^32 := by exact_mod_cast bp
    nlinarith
  · rw [h]
    have := fr_mono 14 _ _ lp uq (nrm_mono p q hp hpq h)
    have := Nat.div_le_div_right (c := 2^32) this
    push_cast; omega


def Kb : Int := 59543866431248
def lowm (p : Nat) : Int := (Lm p * Kb - 184467440737095516) / 2^64
def highm (p : Nat) : Int := (Lm p * Kb + 15793534762490258745) / 2^64

end B032

namespace OrcaPrep


theorem force_eq {α : Sort _} (x : Nat) (f : Nat → α) : force x f = f x := by cases x <;> rfl

theorem frL_eq (n r : Nat) (h1 : 2^63 ≤ r) (h2 : r < 2^64) : frL n r = B032.fr n r := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    obtain ⟨hb, l, u⟩ := B032.step_range r h1 h2
    simp only [frL, B032.fr]
    generalize hB : r * r / 2^127 = b at hb l u
    rcases hb with hb | hb <;> subst hb
    · have : ¬ (170141183460469231731687303715884105728 ≤ r * r) := by
        intro h; have : 1 ≤ r * r / 2^127 := (Nat.le_div_iff_mul_le (by norm_num)).2 (by norm_num; omega)
        omega
      have e : r * r / 9223372036854775808 = r * r / 2^(63+0) := by norm_num
      rw [if_neg this, e, ih _ l u]; simp
    · have : 170141183460469231731687303715884105728 ≤ r * r := by
        have := Nat.div_mul_le_self (r * r) (2^127); rw [hB] at this; norm_num at this; omega
      have e : r * r / 18446744073709551616 = r * r / 2^(63+1) := by norm_num
      rw [if_pos this, e, ih _ l u]; simp only [one_mul]; rfl

theorem log2_of (m f : Nat) (h1 : 2^m ≤ f) (h2 : f < 2^(m+1)) : Nat.log2 f = m := by
  have hf : f ≠ 0 := by have : 0 < 2^m := Nat.two_pow_pos m; omega
  have a := (Nat.le_log2 hf).2 h1
  have b := (Nat.log2_lt hf).2 h2
  omega

theorem Lnat_eq (m f : Nat) (h1 : Nat.pow 2 m ≤ f) (h2 : f < Nat.pow 2 (m+1)) :
    (Lnat m f : Int) - 274877906944 = B032.Lm f := by
  have h1' : 2^m ≤ f := h1
  have h2' : f < 2^(m+1) := h2
  have hl := log2_of m f h1' h2'
  have hf : f ≠ 0 := by have : 0 < 2^m := Nat.two_pow_pos m; omega
  obtain ⟨nl, nu⟩ := B032.nrm_range f hf
  have hn : nrmL m f = B032.nrm f := by unfold nrmL B032.nrm; rw [hl]; rfl
  unfold Lnat B032.Lm
  rw [hn, frL_eq 14 _ nl nu, hl]
  push_cast; ring

theorem tkP_sound (a m f : Nat) (h1 : Nat.pow 2 m ≤ f) (h2 : f < Nat.pow 2 (m+1)) (h : tkP a (Lnat m f) = true) :
    (a : Int) ≤ B032.highm f ∧ B032.lowm f ≤ (a : Int) - 1 := by
  have e := Lnat_eq m f h1 h2
  unfold tkP at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  unfold B032.highm B032.lowm B032.Kb
  rw [← e]
  generalize Lnat m f = L at *
  omega

theorem tkN_sound (a m f : Nat) (h1 : Nat.pow 2 m ≤ f) (h2 : f < Nat.pow 2 (m+1)) (h : tkN a (Lnat m f) = true) :
    -(a : Int) ≤ B032.highm f ∧ B032.lowm f ≤ -(a : Int) - 1 := by
  have e := Lnat_eq m f h1 h2
  unfold tkN at h
  simp only [Bool.and_eq_true, Nat.ble_eq, Nat.blt_eq] at h
  unfold B032.highm B032.lowm B032.Kb
  rw [← e]
  generalize Lnat m f = L at *
  omega

def GoodT (t : Int) : Prop :=
  okB t = true ∧ F (t - 1) < F t ∧ t ≤ B032.highm (F t) ∧ B032.lowm (F t) ≤ t - 1

theorem F_pos (a : Nat) : F (a : Int) = P18 a / 2^32 := by simp [F]
theorem F_neg (a : Nat) (h : 0 < a) : F (-(a : Int)) = N18 a := by
  unfold F; rw [if_neg (by omega)]; congr 1; omega

theorem tblNr_spec : ∀ i < 256, tblNr.getD i 0 = N7 (255 - i) := by decide +kernel

theorem dt_getD (l : List Nat) (b n k : Nat) (hk : k < n) :
    ((l.drop b).take n).getD k 0 = l.getD (b + k) 0 := by
  simp [List.getD_eq_getElem?_getD, List.getElem?_take, hk, List.getElem?_drop]

def IG (s e : Int) : Prop := ∀ t : Int, s ≤ t → t < e → GoodT t

theorem IG_app {s e f : Int} (h1 : IG s e) (h2 : IG e f) : IG s f := by
  intro t ht1 ht2
  by_cases h : t < e
  · exact h1 t ht1 h
  · exact h2 t (by omega) ht2

theorem IG_eq {s e s' e' : Int} (h : IG s e) (h1 : s = s') (h2 : e = e') : IG s' e' := by subst h1 h2; exact h

def stepM (m f : Nat) : Nat := if Nat.blt f (Nat.pow 2 (m+1)) then m else m + 1

theorem tblP_len : tblP.length = 256 := by decide +kernel
theorem tblNr_len : tblNr.length = 256 := by decide +kernel

theorem blockP (h : Nat) : ∀ k < tblP.length, GP h (tblP.getD k 0) = P18 (256*h + k) := by
  intro k hk; rw [tblP_len] at hk
  rw [tblP_spec k hk, P18_split]; congr 2 <;> omega
theorem blockN (h : Nat) : ∀ k < tblNr.length, GN h (tblNr.getD k 0) = N18 (256*h + 255 - k) := by
  intro k hk; rw [tblNr_len] at hk
  rw [tblNr_spec k hk, N18_split]; congr 2 <;> omega

def cT : Nat := 18447524504564044945
def nx (θ d : Nat) : Nat := θ * cT / 18446744073709551616 + d
def anc : List Nat := [9223372036854775808, 9631725603661576982, 10058158527438640872, 10503471249702896439, 10968499650544839024, 11454116617628225966, 11961233684655323371, 12490802742373206727, 13043817825332782213, 13621316977754388160, 14224384202002324190, 14854151493325717733, 15511800964685064949, 16198567065652879634, 16915738899553466672, 17664662643191237678]
def Dch : List Nat := [9137640339360136176831330522184300069869205735788304715274558314782134944642432899816427933888850446697287801012278770766384733264723747116936951731420826003323327346063999654304503011016279113539819245285293897304803765026906904679292092748333752096457706151884379646140261322744045110334788197395837516960917377040870272563809569111541239550147299849750465892999621797853448680197461727199163535840478318021638171416844993951124831940150346403057562829302741565953082894318776180188759055385296322614693495231289929397501272170726705235921344856953377039912471653506772094788870145733345944914399922276696863610198, 10772435544817792940189319907568629219723444327930285453479600067978152182610691383798353761553255818990612716773128285242250507615195246588078623894668260279994494339363988407363175356282980879376172345132941623474870315393574468085368113424006985589629515316453696625787821523870538830635087892653228916507130895459460801365449272084815958891651069547740855862971249582274732380813906763432967842213221647237708046420410216141878471953929425684514240730001892221606016925512395872340228110252829141444895261458424492263923548013476295095355349573869305704446329767899458314202781481734373253238544728890142417510741, 8650447063085052554266588264374259094436462772058715632875824081504565423692192408146514104765903941047849630717550150030073485605576486114677613699538317957239630494568563561466674275897957122628477174498163239325707076856783164652587782273808152523872679390807938431856277162053468887964363669257585801511276723576400491638619016857778616037015515824706607575563379526407719883327067630888671912670639078501221165924363690899934304672495062407937699719111461197817861682856660115546931756986653561414937661551328948193195721262085170523579776933967608100362610631627959406604493670910073998800283129619258039965017, 10267505296443525664512292931491468037973781230620526993584542823217910713203298797123157541026872739919017057808427421493875243944363661879955697543649519034914482774845571496848105476243133821216513142827224173917122411087648673383850251199916832351714448597011011794519288795675124154856378669844018860299278753503794293824543130476605002722037379760412768018549110044343905365781071282745129538844920789819401288507233480903207502358805996110971610035997231060145564211817750504734155990356628998977890150798171679001247184901748525531115083059676579360123149246597658092917548153317639568187788774265836589307221, 3166361900752385698660865696224994936968278895497999554169446399849747293603522542492727601575437814006826014608649357702068643077585664720274776142901146507178720045623688350839555387437463649892315160509570190727636652812868956752091637828615015667941661397158458078113168149067697467376868092962782997220267522660407305255836695433847038034146224006531869188351982216735436158953624163221446382524405807323147201037106073798610681044662745976990651693813576919297577062905631128592031192862468352062363036813300994820328808165039913391237577618445976838261022079260810924093036383919028491240782543241140667503697, 10772342580515584108418531988084322072220479327989313551928830692908124088454841455743448857322003554142137397559091451331109903354031749574174315964256905855327680960485027095680246245039879282549852459491717569696944732817760346997753719835260993532809011784247965895067698407066465363035730693771947141614399314760710860540648407552021723590891166199930177658675313911947636960585603777047571675289922508603068734416470213313243991423409166320953051657158084984716942574371070944560054279262039927650621203088004895163397362318502262900214478526294737055849967822413670093846827124709556074755800409785813907674454, 12792117447230217409818878751301153380150887304598711518563595257433844344417036855652715154097639454543301925103145401142734540512462476304239458155685420915909171915191140351719327375428238843135501895102586912338184620085112569301201297595717382721146971845411960414121305872943258285279878619540766966602347118435630160062820746386217816207215088712011238408676931445586138169071355135909410312201857983549308554282294793871837094822480912064945632746537445546594324259693484178606087769224492119942855878428993639884573508566329049995784236459055581738517863041567161588010247322489663958694610985592467612864857, 11277288606949736405157820320766441278325100893644596316370065220130539325383193803485298165442121558184631323106947969167088223134514685073651510312374200124958131943020481282971917549585819552660996352047351311445252599799911126308967883354907527494538917635780540328292160422347899908185211639134740417780350915617161191690011637868218102542958159480371939322184541499277957527234583187094464255539548990630751064772089338029992710176703954525423066334066376986659992540502036713515257854303130116986058065605227459966105681916750956788919391625815686789549877055744459185358572596149430644742109538043892679923030, 16831896915426885882910567063330813793100274888477380484512841441191104972487041685238414335941914885942189503216857454359156177444639197801910673740003612151058162795316698956718761709210239105989776283847651179894410934057264446354550505660906480350377925127880539066077122695701777219001068075932623787401536332196679869028545861685882958623268070878578936915205317902973980173966621832145692805491356795630203539970580977087988316327428565868760025083880021322386496563451779737496147959115768263628423159046388988116540202593893339457965088854737998754279139491102173867321630152679799172652500079006092583593558, 4720788177894251203090032640278192251163765683792619880255132323367009585028576981444751415528725364038249813777626555118219153064262560365268919565926163972758714871903942758345143899301822091554025746981427147448627171045373455053937218582579839211019084593266274044055843229796292996945272500249675837703945651515332211023555310330077192311682346075603506703747884969235500790010700663422489789154855458977640031125670682517116683002466999630707558748334942506388343593671388529110166905569644565264850290990070564439486264176435449123305304809740030411641308105769431842157055514105505239443028681089603377337749, 12918511845204109512031430677936630389474579461728761357633003131829264104250344626173615407528345240474771687796865360824697271886287193598021459439333883028467145199778416869502297081823386102952607754573596524905431756231692611714907947612991767316472952072540128515667832204756470115414227233089176031013177054103741316950862044693447064413124760873805292915937428821412538940594748507675232548042699963690389011337286948835873312088626971404952127868521210661852223962589748772181729636937393694400624945529520128317704376388499165452119026057008875388363058074138513300826335340493688822136155106567322274731353, 12918518009567462386674231448207156532582528293630862089613798845857808768588932925654503620918989120011484083573151160053362913583422110905162017727819736180507589856725151852834785925043410053760561353490287778667606513632780516627419061637046839320051799476830493371449353376535905405153705239950381824184390357600034786424675833952202026360835672738191154962495752709988050562012330350022837976206650080458021430465535042467760955192771314287443811964013034992924703799873208768089636861309306596341811604413926871852545907233129493974933943771918958028634102810908028558763497569152763866714469868034840617064070, 13305022269641284859147210754606757127307463659614386490041921179055138972744806687839937379056830055100214680732793594737854912426015536809861810163343344606168716574485107908962391308012647365110170913969066819427113737407216557984005360143699352595654054269989057229059205664468620666691045355238696283501879667051671977259430049295124196590288571024897405069008600445767691815012120068644588799509088842699616480219593358927373622356750655691481406807641947607405157718514182288155378764870511019572259085151654425901945943666733771388778289911862624366567434469754329407773058693299239653631052755420103073944930, 18852080000847558243667976248120839599394497629245731232656865093418034105869113867492432676168499931231218276782990450423751900463455493377017111495299227471855066984727633788855638056212948788475617366635043127976208948578937598901854190667622760700495892615064699472881095948053595521781711347787691867054078633156247555217157593006938474797786163784292470630555429551676687832041070281599097867779218289116256005437029745415843562015697487588329592982820594598758172982861418889126393929577348018774511096600977029380701331992469223243562586233393414296329844597065685009899060181276286383093957193754481532508502, 19009764226172639038215677381609492454676725878628814044375177960205648321328253348030353637278316971976778815144739210961554686341587633902569168149943163538349036846949648554797779486251545062124925464378509584191038924470455704928639437875302014492452757982426156482576708130681159654576733778076915881733855377719295950643550912665537720701850193227899187348237213010430108840126023282445591015774225820319161083380598869108335358477967959209780283768561521684440739314212520108234728743777668697671938708767061743925828651446483696803271812599036375294645772751988307213610815114813931677218175696645942060554581, 4752353806097508944749970724251810903594574242860458263351927477174408790235811663883912646756468535998404433238102193241753915422113008277164035607835889511573795648147361130376382566038872937488995704593748847164744939819541946929403459039164432974174003514573084740181198162868520731894482602616262863838676411791688171751920359999744477664050814566030364739745333906120231781721090414804744585870505287993873092962980237525315064044194874890439230695500817303901667547795583489335452309008582101241713095269244354282730759306039440444285425690548639121172791859180548650699011247936592348667941164606218892052069]
def itr (θ D : Nat) : Nat → Nat
  | 0 => θ
  | r+1 => itr (nx θ (D % 4)) (D / 4) r
def thr (j : Nat) : Nat :=
  if j < 16384 then itr (anc.getD (j / 1024) 0) (Dch.getD (j / 1024) 0) (j % 1024) else 18446744073709551616
/-- check thresholds j0+1 .. j0+n of one chunk, carrying θ = thr j and D; returns final θ or 0 -/
def vth (j θ D : Nat) : Nat → Nat
  | 0 => θ
  | n+1 => force (nx θ (D % 4)) (fun t =>
      if Nat.ble 9223372036854775809 t && Nat.blt t 18446744073709551616 &&
         Nat.blt (frL 14 (t - 1)) ((j+1) * 1125899906842624) && Nat.ble ((j+1) * 1125899906842624) (frL 14 t)
      then vth (j+1) t (D / 4) n else 0)
theorem vt0 : vth 0 (anc.getD 0 0) (Dch.getD 0 0) 1024 = anc.getD 1 0 := by decide +kernel
theorem vt1 : vth 1024 (anc.getD 1 0) (Dch.getD 1 0) 1024 = anc.getD 2 0 := by decide +kernel
theorem vt2 : vth 2048 (anc.getD 2 0) (Dch.getD 2 0) 1024 = anc.getD 3 0 := by decide +kernel
theorem vt3 : vth 3072 (anc.getD 3 0) (Dch.getD 3 0) 1024 = anc.getD 4 0 := by decide +kernel
theorem vt4 : vth 4096 (anc.getD 4 0) (Dch.getD 4 0) 1024 = anc.getD 5 0 := by decide +kernel
theorem vt5 : vth 5120 (anc.getD 5 0) (Dch.getD 5 0) 1024 = anc.getD 6 0 := by decide +kernel
theorem vt6 : vth 6144 (anc.getD 6 0) (Dch.getD 6 0) 1024 = anc.getD 7 0 := by decide +kernel
theorem vt7 : vth 7168 (anc.getD 7 0) (Dch.getD 7 0) 1024 = anc.getD 8 0 := by decide +kernel
theorem vt8 : vth 8192 (anc.getD 8 0) (Dch.getD 8 0) 1024 = anc.getD 9 0 := by decide +kernel
theorem vt9 : vth 9216 (anc.getD 9 0) (Dch.getD 9 0) 1024 = anc.getD 10 0 := by decide +kernel
theorem vt10 : vth 10240 (anc.getD 10 0) (Dch.getD 10 0) 1024 = anc.getD 11 0 := by decide +kernel
theorem vt11 : vth 11264 (anc.getD 11 0) (Dch.getD 11 0) 1024 = anc.getD 12 0 := by decide +kernel
theorem vt12 : vth 12288 (anc.getD 12 0) (Dch.getD 12 0) 1024 = anc.getD 13 0 := by decide +kernel
theorem vt13 : vth 13312 (anc.getD 13 0) (Dch.getD 13 0) 1024 = anc.getD 14 0 := by decide +kernel
theorem vt14 : vth 14336 (anc.getD 14 0) (Dch.getD 14 0) 1024 = anc.getD 15 0 := by decide +kernel
theorem vt15 : Nat.blt 0 (vth 15360 (anc.getD 15 0) (Dch.getD 15 0) 1023) = true := by decide +kernel

theorem itr_succ (r : Nat) : ∀ θ D, itr θ D (r+1) = nx (itr θ D r) ((D / 4^r) % 4) := by
  induction r with
  | zero => intro θ D; simp [itr]
  | succ r ih =>
    intro θ D
    rw [show r + 1 + 1 = (r+1) + 1 from rfl]
    simp only [itr] at *
    rw [ih]; congr 2; rw [Nat.div_div_eq_div_mul, ← pow_succ']

def PT (j t : Nat) : Prop := 9223372036854775809 ≤ t ∧ t < 18446744073709551616 ∧
  frL 14 (t - 1) < j * 1125899906842624 ∧ j * 1125899906842624 ≤ frL 14 t

theorem vth_sound : ∀ (n j θ D : Nat), vth j θ D n ≠ 0 →
    (∀ i, 1 ≤ i → i ≤ n → PT (j + i) (itr θ D i)) ∧ vth j θ D n = itr θ D n := by
  intro n
  induction n with
  | zero => intro j θ D _; exact ⟨fun i h1 h2 => by omega, rfl⟩
  | succ n ih =>
    intro j θ D hne
    simp only [vth, force_eq] at hne ⊢
    split at hne
    · rename_i hc
      have hc' := hc
      simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hc
      obtain ⟨⟨⟨h1, h2⟩, h3⟩, h4⟩ := hc
      obtain ⟨IH, IHr⟩ := ih (j+1) _ _ hne
      refine ⟨fun i hi1 hi2 => ?_, by rw [if_pos hc', IHr]; rfl⟩
      rcases Nat.lt_or_ge i 2 with hi | hi
      · have : i = 1 := by omega
        subst this; exact ⟨h1, h2, h3, h4⟩
      · obtain ⟨i', rfl⟩ : ∃ i', i = i' + 1 := ⟨i - 1, by omega⟩
        have := IH i' (by omega) (by omega)
        rw [show j + 1 + i' = j + (i' + 1) by omega] at this
        simp only [itr]; exact this
    · exact absurd rfl hne

theorem ne_of_blt {x : Nat} (h : Nat.blt 0 x = true) : x ≠ 0 := by simp [Nat.blt_eq] at h; omega
theorem ck0 : vth 0 (anc.getD 0 0) (Dch.getD 0 0) 1024 ≠ 0 := by rw [vt0]; decide
theorem ck1 : vth 1024 (anc.getD 1 0) (Dch.getD 1 0) 1024 ≠ 0 := by rw [vt1]; decide
theorem ck2 : vth 2048 (anc.getD 2 0) (Dch.getD 2 0) 1024 ≠ 0 := by rw [vt2]; decide
theorem ck3 : vth 3072 (anc.getD 3 0) (Dch.getD 3 0) 1024 ≠ 0 := by rw [vt3]; decide
theorem ck4 : vth 4096 (anc.getD 4 0) (Dch.getD 4 0) 1024 ≠ 0 := by rw [vt4]; decide
theorem ck5 : vth 5120 (anc.getD 5 0) (Dch.getD 5 0) 1024 ≠ 0 := by rw [vt5]; decide
theorem ck6 : vth 6144 (anc.getD 6 0) (Dch.getD 6 0) 1024 ≠ 0 := by rw [vt6]; decide
theorem ck7 : vth 7168 (anc.getD 7 0) (Dch.getD 7 0) 1024 ≠ 0 := by rw [vt7]; decide
theorem ck8 : vth 8192 (anc.getD 8 0) (Dch.getD 8 0) 1024 ≠ 0 := by rw [vt8]; decide
theorem ck9 : vth 9216 (anc.getD 9 0) (Dch.getD 9 0) 1024 ≠ 0 := by rw [vt9]; decide
theorem ck10 : vth 10240 (anc.getD 10 0) (Dch.getD 10 0) 1024 ≠ 0 := by rw [vt10]; decide
theorem ck11 : vth 11264 (anc.getD 11 0) (Dch.getD 11 0) 1024 ≠ 0 := by rw [vt11]; decide
theorem ck12 : vth 12288 (anc.getD 12 0) (Dch.getD 12 0) 1024 ≠ 0 := by rw [vt12]; decide
theorem ck13 : vth 13312 (anc.getD 13 0) (Dch.getD 13 0) 1024 ≠ 0 := by rw [vt13]; decide
theorem ck14 : vth 14336 (anc.getD 14 0) (Dch.getD 14 0) 1024 ≠ 0 := by rw [vt14]; decide
theorem ck15 : vth 15360 (anc.getD 15 0) (Dch.getD 15 0) 1023 ≠ 0 := ne_of_blt vt15
theorem lk0 : itr (anc.getD 0 0) (Dch.getD 0 0) 1024 = anc.getD 1 0 := by rw [← (vth_sound _ _ _ _ ck0).2, vt0]
theorem lk1 : itr (anc.getD 1 0) (Dch.getD 1 0) 1024 = anc.getD 2 0 := by rw [← (vth_sound _ _ _ _ ck1).2, vt1]
theorem lk2 : itr (anc.getD 2 0) (Dch.getD 2 0) 1024 = anc.getD 3 0 := by rw [← (vth_sound _ _ _ _ ck2).2, vt2]
theorem lk3 : itr (anc.getD 3 0) (Dch.getD 3 0) 1024 = anc.getD 4 0 := by rw [← (vth_sound _ _ _ _ ck3).2, vt3]
theorem lk4 : itr (anc.getD 4 0) (Dch.getD 4 0) 1024 = anc.getD 5 0 := by rw [← (vth_sound _ _ _ _ ck4).2, vt4]
theorem lk5 : itr (anc.getD 5 0) (Dch.getD 5 0) 1024 = anc.getD 6 0 := by rw [← (vth_sound _ _ _ _ ck5).2, vt5]
theorem lk6 : itr (anc.getD 6 0) (Dch.getD 6 0) 1024 = anc.getD 7 0 := by rw [← (vth_sound _ _ _ _ ck6).2, vt6]
theorem lk7 : itr (anc.getD 7 0) (Dch.getD 7 0) 1024 = anc.getD 8 0 := by rw [← (vth_sound _ _ _ _ ck7).2, vt7]
theorem lk8 : itr (anc.getD 8 0) (Dch.getD 8 0) 1024 = anc.getD 9 0 := by rw [← (vth_sound _ _ _ _ ck8).2, vt8]
theorem lk9 : itr (anc.getD 9 0) (Dch.getD 9 0) 1024 = anc.getD 10 0 := by rw [← (vth_sound _ _ _ _ ck9).2, vt9]
theorem lk10 : itr (anc.getD 10 0) (Dch.getD 10 0) 1024 = anc.getD 11 0 := by rw [← (vth_sound _ _ _ _ ck10).2, vt10]
theorem lk11 : itr (anc.getD 11 0) (Dch.getD 11 0) 1024 = anc.getD 12 0 := by rw [← (vth_sound _ _ _ _ ck11).2, vt11]
theorem lk12 : itr (anc.getD 12 0) (Dch.getD 12 0) 1024 = anc.getD 13 0 := by rw [← (vth_sound _ _ _ _ ck12).2, vt12]
theorem lk13 : itr (anc.getD 13 0) (Dch.getD 13 0) 1024 = anc.getD 14 0 := by rw [← (vth_sound _ _ _ _ ck13).2, vt13]
theorem lk14 : itr (anc.getD 14 0) (Dch.getD 14 0) 1024 = anc.getD 15 0 := by rw [← (vth_sound _ _ _ _ ck14).2, vt14]

theorem thrP (j : Nat) (h1 : 1 ≤ j) (h2 : j ≤ 16383) : PT j (thr j) := by
  obtain ⟨k, r, rfl, hr⟩ : ∃ k r, j = 1024 * k + r ∧ r < 1024 := ⟨j / 1024, j % 1024, by omega, by omega⟩
  have hk : k < 16 := by omega
  rcases (show k = 0 ∨ k = 1 ∨ k = 2 ∨ k = 3 ∨ k = 4 ∨ k = 5 ∨ k = 6 ∨ k = 7 ∨ k = 8 ∨ k = 9 ∨ k = 10 ∨ k = 11 ∨ k = 12 ∨ k = 13 ∨ k = 14 ∨ k = 15 by omega) with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · -- chunk 0
    rw [show 1024 * 0 + r = 0 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      omega
    · have := (vth_sound _ _ _ _ ck0).1 r hr0 (by omega)
      have e : thr (0 + r) = itr (anc.getD 0 0) (Dch.getD 0 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 1
    rw [show 1024 * 1 + r = 1024 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck0).1 1024 (by norm_num) (by norm_num)
      rw [lk0] at this
      simp only [thr, show 1024 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck1).1 r hr0 (by omega)
      have e : thr (1024 + r) = itr (anc.getD 1 0) (Dch.getD 1 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 2
    rw [show 1024 * 2 + r = 2048 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck1).1 1024 (by norm_num) (by norm_num)
      rw [lk1] at this
      simp only [thr, show 2048 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck2).1 r hr0 (by omega)
      have e : thr (2048 + r) = itr (anc.getD 2 0) (Dch.getD 2 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 3
    rw [show 1024 * 3 + r = 3072 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck2).1 1024 (by norm_num) (by norm_num)
      rw [lk2] at this
      simp only [thr, show 3072 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck3).1 r hr0 (by omega)
      have e : thr (3072 + r) = itr (anc.getD 3 0) (Dch.getD 3 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 4
    rw [show 1024 * 4 + r = 4096 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck3).1 1024 (by norm_num) (by norm_num)
      rw [lk3] at this
      simp only [thr, show 4096 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck4).1 r hr0 (by omega)
      have e : thr (4096 + r) = itr (anc.getD 4 0) (Dch.getD 4 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 5
    rw [show 1024 * 5 + r = 5120 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck4).1 1024 (by norm_num) (by norm_num)
      rw [lk4] at this
      simp only [thr, show 5120 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck5).1 r hr0 (by omega)
      have e : thr (5120 + r) = itr (anc.getD 5 0) (Dch.getD 5 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 6
    rw [show 1024 * 6 + r = 6144 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck5).1 1024 (by norm_num) (by norm_num)
      rw [lk5] at this
      simp only [thr, show 6144 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck6).1 r hr0 (by omega)
      have e : thr (6144 + r) = itr (anc.getD 6 0) (Dch.getD 6 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 7
    rw [show 1024 * 7 + r = 7168 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck6).1 1024 (by norm_num) (by norm_num)
      rw [lk6] at this
      simp only [thr, show 7168 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck7).1 r hr0 (by omega)
      have e : thr (7168 + r) = itr (anc.getD 7 0) (Dch.getD 7 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 8
    rw [show 1024 * 8 + r = 8192 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck7).1 1024 (by norm_num) (by norm_num)
      rw [lk7] at this
      simp only [thr, show 8192 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck8).1 r hr0 (by omega)
      have e : thr (8192 + r) = itr (anc.getD 8 0) (Dch.getD 8 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 9
    rw [show 1024 * 9 + r = 9216 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck8).1 1024 (by norm_num) (by norm_num)
      rw [lk8] at this
      simp only [thr, show 9216 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck9).1 r hr0 (by omega)
      have e : thr (9216 + r) = itr (anc.getD 9 0) (Dch.getD 9 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 10
    rw [show 1024 * 10 + r = 10240 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck9).1 1024 (by norm_num) (by norm_num)
      rw [lk9] at this
      simp only [thr, show 10240 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck10).1 r hr0 (by omega)
      have e : thr (10240 + r) = itr (anc.getD 10 0) (Dch.getD 10 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 11
    rw [show 1024 * 11 + r = 11264 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck10).1 1024 (by norm_num) (by norm_num)
      rw [lk10] at this
      simp only [thr, show 11264 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck11).1 r hr0 (by omega)
      have e : thr (11264 + r) = itr (anc.getD 11 0) (Dch.getD 11 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 12
    rw [show 1024 * 12 + r = 12288 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck11).1 1024 (by norm_num) (by norm_num)
      rw [lk11] at this
      simp only [thr, show 12288 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck12).1 r hr0 (by omega)
      have e : thr (12288 + r) = itr (anc.getD 12 0) (Dch.getD 12 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 13
    rw [show 1024 * 13 + r = 13312 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck12).1 1024 (by norm_num) (by norm_num)
      rw [lk12] at this
      simp only [thr, show 13312 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck13).1 r hr0 (by omega)
      have e : thr (13312 + r) = itr (anc.getD 13 0) (Dch.getD 13 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 14
    rw [show 1024 * 14 + r = 14336 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck13).1 1024 (by norm_num) (by norm_num)
      rw [lk13] at this
      simp only [thr, show 14336 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck14).1 r hr0 (by omega)
      have e : thr (14336 + r) = itr (anc.getD 14 0) (Dch.getD 14 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this
  · -- chunk 15
    rw [show 1024 * 15 + r = 15360 + r by norm_num]
    rcases Nat.eq_zero_or_pos r with hr0 | hr0
    · subst hr0
      have := (vth_sound _ _ _ _ ck14).1 1024 (by norm_num) (by norm_num)
      rw [lk14] at this
      simp only [thr, show 15360 + 0 < 16384 by norm_num, ite_true] at *
      simpa [itr] using this
    · have := (vth_sound _ _ _ _ ck15).1 r hr0 (by omega)
      have e : thr (15360 + r) = itr (anc.getD 15 0) (Dch.getD 15 0) r := by
        unfold thr; rw [if_pos (by omega)]; congr 2 <;> omega
      rw [e]; exact this

theorem fr_mulW : ∀ n r, ∃ q, B032.fr n r = q * 1125899906842624 := by
  intro n
  induction n with
  | zero => intro r; exact ⟨0, by simp [B032.fr]⟩
  | succ n ih =>
    intro r
    obtain ⟨q, hq⟩ := ih (r * r / 2 ^ (63 + r * r / 2 ^ 127))
    refine ⟨r * r / 2 ^ 127 * 2^n + q, ?_⟩
    simp only [B032.fr]; rw [hq, pow_add]; ring

theorem thr0 : thr 0 = 9223372036854775808 := by decide +kernel
theorem thr_top : thr 16384 = 18446744073709551616 := by decide +kernel

theorem thr_fr (j r : Nat) (hj : j < 16384) (h1 : 2^63 ≤ r) (h2 : r < 2^64)
    (hlo : thr j ≤ r) (hhi : r < thr (j+1)) : B032.fr 14 r = j * 1125899906842624 := by
  obtain ⟨q, hq⟩ := fr_mulW 14 r
  have upper : B032.fr 14 r < (j+1) * 1125899906842624 := by
    rcases Nat.lt_or_ge (j+1) 16384 with hj1 | hj1
    · obtain ⟨p1, p2, p3, p4⟩ := thrP (j+1) (by omega) (by omega)
      rw [frL_eq 14 _ (by omega) (by omega)] at p3
      have := B032.fr_mono 14 r (thr (j+1) - 1) h1 (by omega) (by omega)
      omega
    · have := B032.fr_lt 14 r h1 h2; norm_num at this; omega
  have lower : j * 1125899906842624 ≤ B032.fr 14 r := by
    rcases Nat.eq_zero_or_pos j with h0 | h0
    · subst h0; simp
    · obtain ⟨p1, p2, p3, p4⟩ := thrP j h0 (by omega)
      rw [frL_eq 14 _ (by omega) (by omega)] at p4
      have := B032.fr_mono 14 (thr j) r (by omega) h2 hlo
      omega
  rw [hq] at upper lower ⊢
  have : q < j + 1 := by nlinarith
  have : j ≤ q := by nlinarith
  congr 1; omega


def nxtT (j hi D : Nat) : Nat × Nat :=
  if j + 2 = 16384 then (18446744073709551616, 0)
  else if (j + 2) % 1024 = 0 then (anc.getD ((j+2)/1024) 0, Dch.getD ((j+2)/1024) 0)
  else (nx hi (D % 4), D / 4)

def Inv (j lo hi D : Nat) : Prop :=
  j < 16384 ∧ lo = thr j ∧ hi = thr (j+1) ∧ (j + 1 < 16384 → D = Dch.getD ((j+1)/1024) 0 / 4^((j+1)%1024))

theorem nxtT_ok (j lo hi D : Nat) (h : Inv j lo hi D) (hj : j + 1 < 16384) :
    Inv (j+1) hi (nxtT j hi D).1 (nxtT j hi D).2 := by
  obtain ⟨h0, h1, h2, h3⟩ := h
  have hD := h3 hj
  refine ⟨hj, h2, ?_, ?_⟩
  · unfold nxtT
    split_ifs with e1 e2
    · rw [show j + 1 + 1 = 16384 by omega, thr_top]
    · unfold thr; rw [if_pos (by omega), show (j + 1 + 1) % 1024 = 0 by omega, show (j+1+1)/1024 = (j+2)/1024 by omega]; rfl
    · rw [h2, hD]
      unfold thr
      rw [if_pos (by omega), if_pos (by omega)]
      rw [show (j + 1 + 1) / 1024 = (j+1)/1024 by omega, show (j + 1 + 1) % 1024 = (j+1)%1024 + 1 by omega, itr_succ]
  · intro hj2
    unfold nxtT
    split_ifs with e1 e2
    · omega
    · simp only; rw [show (j+1+1) % 1024 = 0 by omega, pow_zero, Nat.div_one]
    · simp only; rw [hD, Nat.div_div_eq_div_mul, ← pow_succ, show (j + 1 + 1) / 1024 = (j+1)/1024 by omega,
        show (j + 1 + 1) % 1024 = (j+1)%1024 + 1 by omega]

def adv (r : Nat) : Nat → Nat → Nat → Nat → Nat → Nat × Nat × Nat × Nat
  | 0, j, lo, hi, D => (j, lo, hi, D)
  | n+1, j, lo, hi, D =>
    if Nat.ble hi r && Nat.blt (j+1) 16384 then
      Prod.casesOn (motive := fun _ => Nat × Nat × Nat × Nat) (nxtT j hi D) (fun h2 D2 => adv r n (j+1) hi h2 D2)
    else (j, lo, hi, D)

theorem adv_ok (r : Nat) : ∀ n j lo hi D, Inv j lo hi D →
    Inv (adv r n j lo hi D).1 (adv r n j lo hi D).2.1 (adv r n j lo hi D).2.2.1 (adv r n j lo hi D).2.2.2 := by
  intro n
  induction n with
  | zero => intro j lo hi D h; exact h
  | succ n ih =>
    intro j lo hi D h
    simp only [adv]
    split
    · rename_i hc
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      have := nxtT_ok j lo hi D h hc.2
      generalize nxtT j hi D = p at this
      rcases p with ⟨h2, D2⟩
      exact ih _ _ _ _ this
    · exact h

def rstJ : Nat × Nat × Nat × Nat := (0, 9223372036854775808, 9223762252282022474, Dch.getD 0 0 / 4)
theorem rst_ok : Inv rstJ.1 rstJ.2.1 rstJ.2.2.1 rstJ.2.2.2 := by
  unfold Inv rstJ; refine ⟨by norm_num, thr0.symm, ?_, fun _ => by norm_num⟩
  decide +kernel

/-- the log value through thresholds -/
def Lt (m j : Nat) : Nat := m * 4294967296 + j * 262144

theorem Lt_eq (m j f lo hi D : Nat) (hI : Inv j lo hi D) (h1 : Nat.pow 2 m ≤ f) (h2 : f < Nat.pow 2 (m+1))
    (hlo : lo ≤ nrmL m f) (hhi : nrmL m f < hi) : Lt m j = Lnat m f := by
  obtain ⟨hj, rfl, rfl, _⟩ := hI
  have hl := log2_of m f h1 h2
  have hf : f ≠ 0 := by have : 0 < 2^m := Nat.two_pow_pos m; have : 2^m ≤ f := h1; omega
  obtain ⟨nl, nu⟩ := B032.nrm_range f hf
  have hn : nrmL m f = B032.nrm f := by unfold nrmL B032.nrm; rw [hl]; rfl
  rw [hn] at hlo hhi
  have := thr_fr j _ hj nl nu hlo hhi
  unfold Lt Lnat; rw [hn, frL_eq 14 _ nl nu, this]; omega

def stF (m f : Nat) (st : Nat × Nat × Nat × Nat) : Nat × (Nat × Nat × Nat × Nat) :=
  if Nat.blt f (Nat.pow 2 (m+1)) then (m, st) else (m+1, rstJ)

def okT (mm f v : Nat) (sj : Nat × Nat × Nat × Nat) : Bool :=
  okF mm v f && Nat.ble sj.2.1 (nrmL mm f) && Nat.blt (nrmL mm f) sj.2.2.1

/-- positive walker with threshold pointer: returns (price, m, state), price 0 on failure -/
def vQ (h a v m : Nat) (st : Nat × Nat × Nat × Nat) : List Nat → Nat × Nat × (Nat × Nat × Nat × Nat)
  | [] => (v, m, st)
  | x :: xs => force a (fun aa => force (GP h x) (fun g => force (g / 4294967296) (fun f =>
      Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat)) (stF m f st) (fun mm st0 =>
      Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat))
        (adv (nrmL mm f) 20000 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2) (fun j1 rest =>
      if Nat.blt g 340282366920938463463374607431768211456 && okT mm f v (j1, rest) && tkP aa (Lt mm j1)
      then vQ h (aa+1) f mm (j1, rest) xs else (0, 0, rstJ))))))
def vS (h a v m : Nat) (st : Nat × Nat × Nat × Nat) : List Nat → Nat × Nat × (Nat × Nat × Nat × Nat)
  | [] => (v, m, st)
  | x :: xs => force a (fun aa => force (GN h x) (fun f =>
      Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat)) (stF m f st) (fun mm st0 =>
      Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat))
        (adv (nrmL mm f) 20000 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2) (fun j1 rest =>
      if okT mm f v (j1, rest) && tkN aa (Lt mm j1)
      then vS h (aa-1) f mm (j1, rest) xs else (0, 0, rstJ)))))
def eP (h v m : Nat) (st : Nat × Nat × Nat × Nat) : Nat → Nat × Nat × (Nat × Nat × Nat × Nat)
  | 0 => (v, m, st)
  | k+1 => Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat)) (vQ h (256*h) v m st tblP) (fun r rest =>
      if Nat.blt 0 r then eP (h+1) r rest.1 rest.2 k else (0, 0, rstJ))
def eN (h v m : Nat) (st : Nat × Nat × Nat × Nat) : Nat → Nat × Nat × (Nat × Nat × Nat × Nat)
  | 0 => (v, m, st)
  | k+1 => Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat)) (vS h (256*h+255) v m st tblNr) (fun r rest =>
      if Nat.blt 0 r then eN (h-1) r rest.1 rest.2 k else (0, 0, rstJ))


theorem vQ_nil (h a v m : Nat) (st : Nat × Nat × Nat × Nat) : vQ h a v m st [] = (v, m, st) := rfl
theorem vQ_cons (h a v m : Nat) (st : Nat × Nat × Nat × Nat) (x : Nat) (xs : List Nat) :
    vQ h a v m st (x :: xs) = force a (fun aa => force (GP h x) (fun g => force (g / 4294967296) (fun f =>
      Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat)) (stF m f st) (fun mm st0 =>
      Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat))
        (adv (nrmL mm f) 20000 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2) (fun j1 rest =>
      if Nat.blt g 340282366920938463463374607431768211456 && okT mm f v (j1, rest) && tkP aa (Lt mm j1)
      then vQ h (aa+1) f mm (j1, rest) xs else (0, 0, rstJ)))))) := rfl
theorem vS_nil (h a v m : Nat) (st : Nat × Nat × Nat × Nat) : vS h a v m st [] = (v, m, st) := rfl
theorem vS_cons (h a v m : Nat) (st : Nat × Nat × Nat × Nat) (x : Nat) (xs : List Nat) :
    vS h a v m st (x :: xs) = force a (fun aa => force (GN h x) (fun f =>
      Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat)) (stF m f st) (fun mm st0 =>
      Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat))
        (adv (nrmL mm f) 20000 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2) (fun j1 rest =>
      if okT mm f v (j1, rest) && tkN aa (Lt mm j1)
      then vS h (aa-1) f mm (j1, rest) xs else (0, 0, rstJ))))) := rfl
theorem eP_succ (h v m : Nat) (st : Nat × Nat × Nat × Nat) (k : Nat) :
    eP h v m st (k+1) = Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat)) (vQ h (256*h) v m st tblP) (fun r rest =>
      if Nat.blt 0 r then eP (h+1) r rest.1 rest.2 k else (0, 0, rstJ)) := rfl
theorem eN_succ (h v m : Nat) (st : Nat × Nat × Nat × Nat) (k : Nat) :
    eN h v m st (k+1) = Prod.casesOn (motive := fun _ => Nat × Nat × (Nat × Nat × Nat × Nat)) (vS h (256*h+255) v m st tblNr) (fun r rest =>
      if Nat.blt 0 r then eN (h-1) r rest.1 rest.2 k else (0, 0, rstJ)) := rfl

theorem vQ_cons_eq (h a v m : Nat) (st : Nat × Nat × Nat × Nat) (x : Nat) (xs : List Nat) (mm : Nat)
    (st0 : Nat × Nat × Nat × Nat) (j1 : Nat) (rest : Nat × Nat × Nat)
    (h1 : stF m (GP h x / 4294967296) st = (mm, st0))
    (h2 : adv (nrmL mm (GP h x / 4294967296)) 20000 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 = (j1, rest)) :
    vQ h a v m st (x :: xs) =
      if Nat.blt (GP h x) 340282366920938463463374607431768211456 && okT mm (GP h x / 4294967296) v (j1, rest)
        && tkP a (Lt mm j1)
      then vQ h (a+1) (GP h x / 4294967296) mm (j1, rest) xs else (0, 0, rstJ) := by
  rw [vQ_cons]; rw [force_eq]; beta_reduce; rw [force_eq]; beta_reduce; rw [force_eq]; beta_reduce; rw [h1]; dsimp only; rw [h2]
theorem vS_cons_eq (h a v m : Nat) (st : Nat × Nat × Nat × Nat) (x : Nat) (xs : List Nat) (mm : Nat)
    (st0 : Nat × Nat × Nat × Nat) (j1 : Nat) (rest : Nat × Nat × Nat)
    (h1 : stF m (GN h x) st = (mm, st0))
    (h2 : adv (nrmL mm (GN h x)) 20000 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 = (j1, rest)) :
    vS h a v m st (x :: xs) =
      if okT mm (GN h x) v (j1, rest) && tkN a (Lt mm j1)
      then vS h (a-1) (GN h x) mm (j1, rest) xs else (0, 0, rstJ) := by
  rw [vS_cons]; rw [force_eq]; beta_reduce; rw [force_eq]; beta_reduce; rw [h1]; dsimp only; rw [h2]

def InvS (st : Nat × Nat × Nat × Nat) : Prop := Inv st.1 st.2.1 st.2.2.1 st.2.2.2

theorem stF_ok (m f : Nat) (st : Nat × Nat × Nat × Nat) (h : InvS st) : InvS (stF m f st).2 := by
  unfold stF; split
  · exact h
  · exact rst_ok

theorem adv_okS (r : Nat) (st : Nat × Nat × Nat × Nat) (h : InvS st) :
    InvS (adv r 20000 st.1 st.2.1 st.2.2.1 st.2.2.2) := adv_ok r 20000 _ _ _ _ h

theorem tick_core (mm f aa : Nat) (st : Nat × Nat × Nat × Nat) (hI : InvS st)
    (hok : okT mm f v st = true) :
    v < f ∧ Nat.pow 2 mm ≤ f ∧ f < Nat.pow 2 (mm+1) ∧ Lt mm st.1 = Lnat mm f := by
  unfold okT okF at hok
  simp only [Bool.and_eq_true, Nat.blt_eq, Nat.ble_eq] at hok
  obtain ⟨⟨⟨⟨h1, h2⟩, h3⟩, h4⟩, h5⟩ := hok
  exact ⟨h1, h2, h3, Lt_eq mm st.1 f st.2.1 st.2.2.1 st.2.2.2 hI h2 h3 h4 h5⟩

theorem vQ_sound (h : Nat) : ∀ (L : List Nat) (a v m : Nat) (st : Nat × Nat × Nat × Nat),
    v = F ((a : Int) - 1) → (∀ k < L.length, GP h (L.getD k 0) = P18 (a + k)) → InvS st →
    (vQ h a v m st L).1 ≠ 0 →
    (∀ k < L.length, GoodT ((a : Int) + k)) ∧ (vQ h a v m st L).1 = F ((a : Int) + L.length - 1)
      ∧ InvS (vQ h a v m st L).2.2 := by
  intro L
  induction L with
  | nil => intro a v m st hv _ hI _; exact ⟨fun k hk => absurd hk (by simp), by rw [vQ_nil]; exact hv, hI⟩
  | cons x xs ih =>
    intro a v m st hv hG hI hne
    have hx : GP h x = P18 a := by simpa using hG 0 (by simp)
    generalize hp : stF m (GP h x / 4294967296) st = p
    rcases p with ⟨mm, st0⟩
    have hI0 : InvS st0 := by have := stF_ok m (GP h x / 4294967296) st hI; rw [hp] at this; exact this
    generalize hq : adv (nrmL mm (GP h x / 4294967296)) 20000 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 = q
    rcases q with ⟨j1, rest⟩
    have hI1 : InvS (j1, rest) := by have := adv_okS (nrmL mm (GP h x / 4294967296)) st0 hI0; rw [hq] at this; exact this
    rw [vQ_cons_eq h a v m st x xs mm st0 j1 rest hp hq, hx] at hne ⊢
    split at hne
    · rename_i hc
      have hc' := hc
      simp only [Bool.and_eq_true, Nat.blt_eq] at hc
      obtain ⟨⟨hg, hok⟩, htk⟩ := hc
      obtain ⟨hv1, hm1, hm2, hL⟩ := tick_core mm _ a (j1, rest) hI1 hok
      simp only at hL
      rw [hL] at htk
      have hF : F (a : Int) = P18 a / 4294967296 := by rw [F_pos]; norm_num
      obtain ⟨hgood, hres, hinv⟩ := ih (a+1) (P18 a / 4294967296) mm (j1, rest) (by push_cast; simp [hF])
        (fun k hk => by have := hG (k+1) (by simp; omega); simpa [Nat.add_assoc, Nat.add_comm 1 k] using this) hI1 hne
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        rcases k with _ | k
        · have tk := tkP_sound a _ _ hm1 hm2 htk
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [okB]; omega
          · simp only [Nat.cast_zero, add_zero]; rw [hF, ← hv]; exact hv1
          · simpa [hF] using tk.1
          · simpa [hF] using tk.2
        · have := hgood k (by simp at hk; omega)
          push_cast at this ⊢; rw [show (a : Int) + (k + 1) = a + 1 + k by ring]; exact this
      · rw [if_pos hc', hres]; simp only [List.length_cons]; push_cast; ring_nf
      · rw [if_pos hc']; exact hinv
    · exact absurd rfl hne

theorem vS_sound (h : Nat) : ∀ (L : List Nat) (a v m : Nat) (st : Nat × Nat × Nat × Nat), L.length ≤ a →
    v = F (-(a : Int) - 1) → (∀ k < L.length, GN h (L.getD k 0) = N18 (a - k)) → InvS st →
    (vS h a v m st L).1 ≠ 0 →
    (∀ k < L.length, GoodT (-(a : Int) + k)) ∧ (vS h a v m st L).1 = F (-(a : Int) + L.length - 1)
      ∧ InvS (vS h a v m st L).2.2 := by
  intro L
  induction L with
  | nil => intro a v m st _ hv _ hI _; exact ⟨fun k hk => absurd hk (by simp), by rw [vS_nil]; simpa using hv, hI⟩
  | cons x xs ih =>
    intro a v m st hla hv hG hI hne
    have ha : 1 ≤ a := by simp at hla; omega
    have hx : GN h x = N18 a := by simpa using hG 0 (by simp)
    generalize hp : stF m (GN h x) st = p
    rcases p with ⟨mm, st0⟩
    have hI0 : InvS st0 := by have := stF_ok m (GN h x) st hI; rw [hp] at this; exact this
    generalize hq : adv (nrmL mm (GN h x)) 20000 st0.1 st0.2.1 st0.2.2.1 st0.2.2.2 = q
    rcases q with ⟨j1, rest⟩
    have hI1 : InvS (j1, rest) := by have := adv_okS (nrmL mm (GN h x)) st0 hI0; rw [hq] at this; exact this
    rw [vS_cons_eq h a v m st x xs mm st0 j1 rest hp hq, hx] at hne ⊢
    split at hne
    · rename_i hc
      have hc' := hc
      simp only [Bool.and_eq_true] at hc
      obtain ⟨hok, htk⟩ := hc
      obtain ⟨hv1, hm1, hm2, hL⟩ := tick_core mm _ a (j1, rest) hI1 hok
      simp only at hL
      rw [hL] at htk
      have hF : F (-(a : Int)) = N18 a := F_neg a (by omega)
      have hcast : ((a - 1 : Nat) : Int) = (a : Int) - 1 := by omega
      obtain ⟨hgood, hres, hinv⟩ := ih (a-1) (N18 a) mm (j1, rest) (by simp at hla; omega) (by rw [hcast]; simp [hF])
        (fun k hk => by have := hG (k+1) (by simp; omega); simpa [Nat.sub_sub, Nat.add_comm 1 k] using this) hI1 hne
      refine ⟨?_, ?_, ?_⟩
      · intro k hk
        rcases k with _ | k
        · have tk := tkN_sound a _ _ hm1 hm2 htk
          refine ⟨?_, ?_, ?_, ?_⟩
          · simp [okB]; omega
          · simp only [Nat.cast_zero, add_zero]; rw [hF, ← hv]; exact hv1
          · simpa [hF] using tk.1
          · simpa [hF] using tk.2
        · have := hgood k (by simp at hk; omega)
          rw [hcast] at this
          push_cast; rw [show -(a : Int) + (k + 1) = -((a : Int) - 1) + k by ring]; exact this
      · rw [if_pos hc', hres, hcast]; simp only [List.length_cons]; push_cast; ring_nf
      · rw [if_pos hc']; exact hinv
    · exact absurd rfl hne


theorem eP_sound : ∀ (k h v m : Nat) (st : Nat × Nat × Nat × Nat), v = F ((256*h : Nat) - 1) → InvS st →
    (eP h v m st k).1 ≠ 0 → IG ((256*h : Nat) : Int) ((256*h : Nat) + 256*k) := by
  intro k
  induction k with
  | zero => intro h v m st _ _ _ t h1 h2; omega
  | succ k ih =>
    intro h v m st hv hI hne
    rw [eP_succ] at hne
    have hs := vQ_sound h tblP (256*h) v m st hv (blockP h) hI
    generalize vQ h (256*h) v m st tblP = p at hne hs
    rcases p with ⟨r, rest⟩
    simp only at hne hs
    split at hne
    · rename_i hc
      have hr : r ≠ 0 := ne_of_blt hc
      obtain ⟨hg, hres, hinv⟩ := hs hr
      simp only [tblP_len] at hres
      have IH := ih (h+1) r rest.1 rest.2 (by rw [hres]; push_cast; ring_nf) hinv hne
      intro t h1 h2
      by_cases hlt : t < ((256*h : Nat) : Int) + 256
      · have := hg (t - (256*h : Nat)).toNat (by rw [tblP_len]; omega)
        rwa [show ((256*h : Nat) : Int) + ((t - (256*h : Nat)).toNat : Nat) = t by omega] at this
      · exact IH t (by push_cast at h1 ⊢; omega) (by push_cast at h2 ⊢; omega)
    · exact absurd rfl hne

theorem eN_sound : ∀ (k h v m : Nat) (st : Nat × Nat × Nat × Nat), k ≤ h →
    v = F (-((256*h+255 : Nat) : Int) - 1) → InvS st → (eN h v m st k).1 ≠ 0 →
    IG (-((256*h+255 : Nat) : Int)) (-((256*h+255 : Nat) : Int) + 256*k) := by
  intro k
  induction k with
  | zero => intro h v m st _ _ _ _ t h1 h2; omega
  | succ k ih =>
    intro h v m st hk hv hI hne
    rw [eN_succ] at hne
    have hs := vS_sound h tblNr (256*h+255) v m st (by rw [tblNr_len]; omega) hv
      (fun j hj => by rw [blockN h j hj]) hI
    generalize vS h (256*h+255) v m st tblNr = p at hne hs
    rcases p with ⟨r, rest⟩
    simp only at hne hs
    split at hne
    · rename_i hc
      have hr : r ≠ 0 := ne_of_blt hc
      obtain ⟨hg, hres, hinv⟩ := hs hr
      simp only [tblNr_len] at hres
      have IH := ih (h-1) r rest.1 rest.2 (by omega) (by rw [hres]; exact congrArg F (by push_cast; omega)) hinv hne
      intro t h1 h2
      by_cases hlt : t < -((256*h+255 : Nat) : Int) + 256
      · have := hg (t + (256*h+255 : Nat)).toNat (by rw [tblNr_len]; omega)
        rwa [show -((256*h+255 : Nat) : Int) + ((t + (256*h+255 : Nat)).toNat : Nat) = t by omega] at this
      · have h3 : ((256*(h-1)+255 : Nat) : Int) = ((256*h+255 : Nat) : Int) - 256 := by omega
        rw [h3] at IH
        exact IH t (by omega) (by push_cast at h2 ⊢; omega)
    · exact absurd rfl hne

theorem pieceQ (h b n m : Nat) (st : Nat × Nat × Nat × Nat) (hb : b + n ≤ 256) (hI : InvS st)
    (hc : Nat.blt 0 (vQ h (256*h+b) (F ((256*h+b : Nat) - 1)) m st ((tblP.drop b).take n)).1 = true) :
    IG ((256*h+b : Nat) : Int) ((256*h+b : Nat) + n) := by
  have hlen : ((tblP.drop b).take n).length = n := by
    simp only [List.length_take, List.length_drop, tblP_len]; omega
  obtain ⟨hg, _⟩ := vQ_sound h _ _ _ m st rfl (fun k hk => by
    rw [hlen] at hk
    rw [dt_getD _ _ _ _ hk, (tblP_spec (b+k) (by omega)), P18_split]
    congr 2 <;> omega) hI (ne_of_blt hc)
  intro t ht1 ht2
  have := hg (t - (256*h+b : Nat)).toNat (by rw [hlen]; omega)
  rwa [show ((256*h+b : Nat) : Int) + ((t - (256*h+b : Nat)).toNat : Nat) = t by omega] at this

theorem pieceS (h b n m : Nat) (st : Nat × Nat × Nat × Nat) (hb : n ≤ b + 1) (hb2 : b < 256) (hpos : n ≤ 256*h+b)
    (hI : InvS st)
    (hc : Nat.blt 0 (vS h (256*h+b) (F (-((256*h+b : Nat) : Int) - 1)) m st ((tblNr.drop (255-b)).take n)).1 = true) :
    IG (-((256*h+b : Nat) : Int)) (-((256*h+b : Nat) : Int) + n) := by
  have hlen : ((tblNr.drop (255-b)).take n).length = n := by
    simp only [List.length_take, List.length_drop, tblNr_len]; omega
  obtain ⟨hg, _⟩ := vS_sound h _ _ _ m st (by have := hlen; omega) rfl (fun k hk => by
    rw [hlen] at hk
    rw [dt_getD _ _ _ _ hk, (tblNr_spec (255-b+k) (by omega)), N18_split]
    congr 2 <;> omega) hI (ne_of_blt hc)
  intro t ht1 ht2
  have := hg (t + (256*h+b : Nat)).toNat (by rw [hlen]; omega)
  rwa [show -((256*h+b : Nat) : Int) + ((t + (256*h+b : Nat)).toNat : Nat) = t by omega] at this

namespace CH
theorem sNt : IG (-443636) (-443391) := IG_eq (pieceS 1732 244 245 31 (16383, 18445963675871538005, 18446744073709551616, 0) (by norm_num) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num)
theorem sN0 : IG (-443391) (-435199) := IG_eq (eN_sound 32 1731 (F (-443392)) 32 (288, 9336439121457003519, 9336834120440692371, Dch.getD 0 0 / Nat.pow 4 289) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN1 : IG (-435199) (-427007) := IG_eq (eN_sound 32 1699 (F (-435200)) 32 (9970, 14062827599909736733, 14063422559351713905, Dch.getD 9 0 / Nat.pow 4 755) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN2 : IG (-427007) (-418815) := IG_eq (eN_sound 32 1667 (F (-427008)) 33 (3267, 10590480539427681217, 10590928593444360511, Dch.getD 3 0 / Nat.pow 4 196) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN3 : IG (-418815) (-410623) := IG_eq (eN_sound 32 1635 (F (-418816)) 33 (12948, 15951027950696960215, 15951702794686981813, Dch.getD 12 0 / Nat.pow 4 661) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN4 : IG (-410623) (-402431) := IG_eq (eN_sound 32 1603 (F (-410624)) 34 (6245, 12012452680341999422, 12012960894077302508, Dch.getD 6 0 / Nat.pow 4 102) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN5 : IG (-402431) (-394239) := IG_eq (eN_sound 32 1571 (F (-402432)) 34 (15927, 18093520334480673066, 18094285821413164106, Dch.getD 15 0 / Nat.pow 4 568) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN6 : IG (-394239) (-386047) := IG_eq (eN_sound 32 1539 (F (-394240)) 35 (9224, 13625927903239496327, 13626504378660540710, Dch.getD 9 0 / Nat.pow 4 9) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN7 : IG (-386047) (-377855) := IG_eq (eN_sound 32 1507 (F (-386048)) 36 (2521, 10261458676477605906, 10261892810486904869, Dch.getD 2 0 / Nat.pow 4 474) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN8 : IG (-377855) (-369663) := IG_eq (eN_sound 32 1475 (F (-377856)) 36 (12203, 15456120091787509344, 15456773997591275372, Dch.getD 11 0 / Nat.pow 4 940) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN9 : IG (-369663) (-361471) := IG_eq (eN_sound 32 1443 (F (-369664)) 37 (5500, 11639745839462857752, 11640238284999873891, Dch.getD 5 0 / Nat.pow 4 381) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN10 : IG (-361471) (-353279) := IG_eq (eN_sound 32 1411 (F (-361472)) 37 (15181, 17531396288681933987, 17532137993696725026, Dch.getD 14 0 / Nat.pow 4 846) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN11 : IG (-353279) (-345087) := IG_eq (eN_sound 32 1379 (F (-353280)) 38 (8478, 13202601674891641757, 13203160240547754246, Dch.getD 8 0 / Nat.pow 4 287) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN12 : IG (-345087) (-336895) := IG_eq (eN_sound 32 1347 (F (-345088)) 39 (1776, 9943079412234548657, 9943500076495459865, Dch.getD 1 0 / Nat.pow 4 753) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN13 : IG (-336895) (-328703) := IG_eq (eN_sound 32 1315 (F (-336896)) 39 (11457, 14975934003191492260, 14976567593646493141, Dch.getD 11 0 / Nat.pow 4 194) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN14 : IG (-328703) (-320511) := IG_eq (eN_sound 32 1283 (F (-328704)) 40 (4754, 11278125717872754752, 11278602864259993193, Dch.getD 4 0 / Nat.pow 4 659) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN15 : IG (-320511) (-312319) := IG_eq (eN_sound 32 1251 (F (-320512)) 40 (14435, 16986736143606979205, 16987454805553533875, Dch.getD 14 0 / Nat.pow 4 100) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN16 : IG (-312319) (-304127) := IG_eq (eN_sound 32 1219 (F (-312320)) 41 (7733, 12792968430742668003, 12793509665946236529, Dch.getD 7 0 / Nat.pow 4 566) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN17 : IG (-304127) (-295935) := IG_eq (eN_sound 32 1187 (F (-304128)) 42 (1030, 9634170812714970554, 9634578407905192644, Dch.getD 1 0 / Nat.pow 4 7) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN18 : IG (-295935) (-287743) := IG_eq (eN_sound 32 1155 (F (-295936)) 42 (10711, 14510666191518262426, 14511280097775641143, Dch.getD 10 0 / Nat.pow 4 472) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN19 : IG (-287743) (-279551) := IG_eq (eN_sound 32 1123 (F (-287744)) 43 (4009, 10928202623963303221, 10928664966069737662, Dch.getD 3 0 / Nat.pow 4 938) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN20 : IG (-279551) (-271359) := IG_eq (eN_sound 32 1091 (F (-279552)) 43 (13690, 16459693670816065137, 16460390035049497592, Dch.getD 13 0 / Nat.pow 4 379) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN21 : IG (-271359) (-263167) := IG_eq (eN_sound 32 1059 (F (-271360)) 44 (6987, 12395520336666672360, 12396044756937782505, Dch.getD 6 0 / Nat.pow 4 844) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN22 : IG (-263167) (-254975) := IG_eq (eN_sound 32 1027 (F (-263168)) 45 (284, 9334859292621282499, 9335254224766771435, Dch.getD 0 0 / Nat.pow 4 285) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN23 : IG (-254975) (-246783) := IG_eq (eN_sound 32 995 (F (-254976)) 45 (9966, 14060448013831458556, 14061042872599713093, Dch.getD 9 0 / Nat.pow 4 751) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN24 : IG (-246783) (-238591) := IG_eq (eN_sound 32 963 (F (-246784)) 46 (3263, 10588688512904220187, 10589136491105200765, Dch.getD 3 0 / Nat.pow 4 192) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN25 : IG (-238591) (-230399) := IG_eq (eN_sound 32 931 (F (-238592)) 46 (12944, 15948328860220593415, 15949003590019542679, Dch.getD 12 0 / Nat.pow 4 657) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN26 : IG (-230399) (-222207) := IG_eq (eN_sound 32 899 (F (-230400)) 47 (6242, 12010928168133721291, 12011436317371118370, Dch.getD 6 0 / Nat.pow 4 99) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN27 : IG (-222207) (-214015) := IG_eq (eN_sound 32 867 (F (-222208)) 47 (15923, 18090458710579712376, 18091224067983341975, Dch.getD 15 0 / Nat.pow 4 564) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN28 : IG (-214015) (-205823) := IG_eq (eN_sound 32 835 (F (-214016)) 48 (9220, 13623622245425531590, 13624198623300554262, Dch.getD 9 0 / Nat.pow 4 5) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN29 : IG (-205823) (-197631) := IG_eq (eN_sound 32 803 (F (-205824)) 49 (2517, 10259722324094993347, 10260156384644012911, Dch.getD 2 0 / Nat.pow 4 470) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN30 : IG (-197631) (-189439) := IG_eq (eN_sound 32 771 (F (-197632)) 49 (12199, 15453504745198545313, 15454158540354211868, Dch.getD 11 0 / Nat.pow 4 936) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN31 : IG (-189439) (-181247) := IG_eq (eN_sound 32 739 (F (-189440)) 50 (5496, 11637776265637287998, 11638268627847068852, Dch.getD 5 0 / Nat.pow 4 377) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN32 : IG (-181247) (-173055) := IG_eq (eN_sound 32 707 (F (-181248)) 50 (15177, 17528429782391151258, 17529171361901244550, Dch.getD 14 0 / Nat.pow 4 842) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN33 : IG (-173055) (-164863) := IG_eq (eN_sound 32 675 (F (-173056)) 51 (8474, 13200367648560918203, 13200926119701539433, Dch.getD 8 0 / Nat.pow 4 283) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN34 : IG (-164863) (-156671) := IG_eq (eN_sound 32 643 (F (-164864)) 52 (1772, 9941396933147290305, 9941817526227152626, Dch.getD 1 0 / Nat.pow 4 749) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN35 : IG (-156671) (-148479) := IG_eq (eN_sound 32 611 (F (-156672)) 52 (11453, 14973399909403452366, 14974033392647935637, Dch.getD 11 0 / Nat.pow 4 190) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN36 : IG (-148479) (-140287) := IG_eq (eN_sound 32 579 (F (-148480)) 53 (4750, 11276217334174195201, 11276694399822983832, Dch.getD 4 0 / Nat.pow 4 655) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN37 : IG (-140287) (-132095) := IG_eq (eN_sound 32 547 (F (-140288)) 53 (14432, 16984580340182079392, 16985298910922538163, Dch.getD 14 0 / Nat.pow 4 97) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN38 : IG (-132095) (-123903) := IG_eq (eN_sound 32 515 (F (-132096)) 54 (7729, 12790803718890704259, 12791344862511285912, Dch.getD 7 0 / Nat.pow 4 562) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN39 : IG (-123903) (-115711) := IG_eq (eN_sound 32 483 (F (-123904)) 55 (1026, 9632540604381773208, 9632948130602377819, Dch.getD 1 0 / Nat.pow 4 3) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN40 : IG (-115711) (-107519) := IG_eq (eN_sound 32 451 (F (-115712)) 55 (10707, 14508210826193574786, 14508824628571219998, Dch.getD 10 0 / Nat.pow 4 468) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN41 : IG (-107519) (-99327) := IG_eq (eN_sound 32 419 (F (-107520)) 56 (4005, 10926353451125206775, 10926815714998239573, Dch.getD 3 0 / Nat.pow 4 934) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN42 : IG (-99327) (-91135) := IG_eq (eN_sound 32 387 (F (-99328)) 56 (13686, 16456908508469905910, 16457604754870802660, Dch.getD 13 0 / Nat.pow 4 375) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN43 : IG (-91135) (-82943) := IG_eq (eN_sound 32 355 (F (-91136)) 57 (6983, 12393422877431209973, 12393947208964605925, Dch.getD 6 0 / Nat.pow 4 840) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN44 : IG (-82943) (-74751) := IG_eq (eN_sound 32 323 (F (-82944)) 58 (281, 9333674596428684924, 9334069478452946059, Dch.getD 0 0 / Nat.pow 4 282) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN45 : IG (-74751) (-66559) := IG_eq (eN_sound 32 291 (F (-74752)) 58 (9962, 14058068830405482252, 14058663588517049261, Dch.getD 9 0 / Nat.pow 4 747) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN46 : IG (-66559) (-58367) := IG_eq (eN_sound 32 259 (F (-66560)) 59 (3259, 10586896789611481204, 10587344692009591921, Dch.getD 3 0 / Nat.pow 4 188) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN47 : IG (-58367) (-50175) := IG_eq (eN_sound 32 227 (F (-58368)) 59 (12940, 15945630226460208941, 15946304842087408266, Dch.getD 12 0 / Nat.pow 4 653) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN48 : IG (-50175) (-41983) := IG_eq (eN_sound 32 195 (F (-50176)) 60 (6238, 12008895786149868083, 12009403849402789962, Dch.getD 6 0 / Nat.pow 4 95) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN49 : IG (-41983) (-33791) := IG_eq (eN_sound 32 163 (F (-41984)) 60 (15919, 18087397604739402000, 18088162832636087874, Dch.getD 15 0 / Nat.pow 4 560) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN50 : IG (-33791) (-25599) := IG_eq (eN_sound 32 131 (F (-33792)) 61 (9216, 13621316977754388160, 13621893258099894987, Dch.getD 9 0 / Nat.pow 4 1) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN51 : IG (-25599) (-17407) := IG_eq (eN_sound 32 99 (F (-25600)) 62 (2514, 10258420252623592455, 10258854258085559963, Dch.getD 2 0 / Nat.pow 4 467) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN52 : IG (-17407) (-9215) := IG_eq (eN_sound 32 67 (F (-17408)) 62 (12195, 15450889841155170975, 15451543525681460940, Dch.getD 11 0 / Nat.pow 4 932) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN53 : IG (-9215) (-1023) := IG_eq (eN_sound 32 35 (F (-9216)) 63 (5492, 11635807025085408913, 11636299303982054372, Dch.getD 5 0 / Nat.pow 4 373) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sN54 : IG (-1023) (-255) := IG_eq (eN_sound 3 3 (F (-1024)) 63 (15173, 17525463778066066432, 17526205232092698761, Dch.getD 14 0 / Nat.pow 4 838) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sNb : IG (-255) 0 := IG_eq (pieceS 0 255 255 63 (16081, 18211787676468425892, 18212558166965903649, Dch.getD 15 0 / Nat.pow 4 722) (by norm_num) (by norm_num) (by norm_num) (by unfold InvS Inv; decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num)
theorem sP0 : IG (0) (8192) := IG_eq (eP_sound 32 0 (F (-1)) 63 (16382, 18445183311048607333, 18445963675871538005, Dch.getD 15 0 / Nat.pow 4 1023) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP1 : IG (8192) (16384) := IG_eq (eP_sound 32 32 (F (8191)) 64 (9680, 13891347095911301485, 13891934800486201318, Dch.getD 9 0 / Nat.pow 4 465) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP2 : IG (16384) (24576) := IG_eq (eP_sound 32 64 (F (16383)) 65 (2977, 10461341436527896277, 10461784027025375550, Dch.getD 2 0 / Nat.pow 4 930) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP3 : IG (24576) (32768) := IG_eq (eP_sound 32 96 (F (24575)) 65 (12658, 15756522948566649015, 15757189563586592791, Dch.getD 12 0 / Nat.pow 4 371) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP4 : IG (32768) (40960) := IG_eq (eP_sound 32 128 (F (32767)) 66 (5955, 11865974212534030129, 11866476229169436374, Dch.getD 5 0 / Nat.pow 4 836) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP5 : IG (40960) (49152) := IG_eq (eP_sound 32 160 (F (40959)) 66 (15637, 17872890026385123538, 17873646179057910746, Dch.getD 15 0 / Nat.pow 4 278) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP6 : IG (49152) (57344) := IG_eq (eP_sound 32 192 (F (49151)) 67 (8934, 13459774903944472018, 13460344349890466588, Dch.getD 8 0 / Nat.pow 4 743) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP7 : IG (57344) (65536) := IG_eq (eP_sound 32 224 (F (57343)) 68 (2231, 10136331628371520146, 10136760468600589739, Dch.getD 2 0 / Nat.pow 4 184) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP8 : IG (65536) (73728) := IG_eq (eP_sound 32 256 (F (65535)) 68 (11913, 15267649939226080283, 15268295871377605987, Dch.getD 11 0 / Nat.pow 4 650) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP9 : IG (73728) (81920) := IG_eq (eP_sound 32 288 (F (73727)) 69 (5210, 11497812116050249606, 11498298556762967120, Dch.getD 5 0 / Nat.pow 4 91) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP10 : IG (81920) (90112) := IG_eq (eP_sound 32 320 (F (81919)) 69 (14891, 17317620456615360736, 17318353117364419942, Dch.getD 14 0 / Nat.pow 4 556) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP11 : IG (90112) (98304) := IG_eq (eP_sound 32 352 (F (90111)) 70 (8188, 13041610666986834928, 13042162421557513432, Dch.getD 7 0 / Nat.pow 4 1021) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP12 : IG (98304) (106496) := IG_eq (eP_sound 32 384 (F (98303)) 71 (1486, 9821834644296314836, 9822250179025560902, Dch.getD 1 0 / Nat.pow 4 463) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP13 : IG (106496) (114688) := IG_eq (eP_sound 32 416 (F (106495)) 71 (11167, 14793319184623207707, 14793945049148996966, Dch.getD 10 0 / Nat.pow 4 928) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP14 : IG (114688) (122880) := IG_eq (eP_sound 32 448 (F (114687)) 72 (4464, 11140601548674310785, 11141072876793325187, Dch.getD 4 0 / Nat.pow 4 369) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP15 : IG (122880) (131072) := IG_eq (eP_sound 32 480 (F (122879)) 72 (14145, 16779601834770479086, 16780311733435828454, Dch.getD 13 0 / Nat.pow 4 834) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP16 : IG (131072) (139264) := IG_eq (eP_sound 32 512 (F (131071)) 73 (7443, 12636972443552019041, 12637507078995700713, Dch.getD 7 0 / Nat.pow 4 276) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP17 : IG (139264) (147456) := IG_eq (eP_sound 32 544 (F (139263)) 74 (740, 9516692840747086826, 9517095465768390178, Dch.getD 0 0 / Nat.pow 4 741) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP18 : IG (147456) (155648) := IG_eq (eP_sound 32 576 (F (147455)) 74 (10421, 14333724795188368011, 14334331215543379286, Dch.getD 10 0 / Nat.pow 4 182) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP19 : IG (155648) (163840) := IG_eq (eP_sound 32 608 (F (155647)) 75 (3719, 10794945376767420792, 10795402081127330375, Dch.getD 3 0 / Nat.pow 4 648) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP20 : IG (163840) (172032) := IG_eq (eP_sound 32 640 (F (163839)) 75 (13400, 16258986057337996891, 16259673930185975950, Dch.getD 13 0 / Nat.pow 4 89) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP21 : IG (172032) (180224) := IG_eq (eP_sound 32 672 (F (172031)) 76 (6697, 12244370785870209634, 12244888811420787364, Dch.getD 6 0 / Nat.pow 4 554) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP22 : IG (180224) (188416) := IG_eq (eP_sound 32 704 (F (180223)) 76 (16378, 18442062181879780578, 18442842414656346077, Dch.getD 15 0 / Nat.pow 4 1019) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP23 : IG (188416) (196608) := IG_eq (eP_sound 32 736 (F (188415)) 77 (9676, 13888996526232258226, 13889584131361039230, Dch.getD 9 0 / Nat.pow 4 461) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP24 : IG (196608) (204800) := IG_eq (eP_sound 32 768 (F (196607)) 78 (2973, 10459571261769966642, 10460013777376235119, Dch.getD 2 0 / Nat.pow 4 926) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP25 : IG (204800) (212992) := IG_eq (eP_sound 32 800 (F (204799)) 78 (12654, 15753856770489437824, 15754523272710742084, Dch.getD 12 0 / Nat.pow 4 367) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP26 : IG (212992) (221184) := IG_eq (eP_sound 32 832 (F (212991)) 79 (5952, 11864468290052460230, 11864970242976440523, Dch.getD 5 0 / Nat.pow 4 833) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP27 : IG (221184) (229376) := IG_eq (eP_sound 32 864 (F (221183)) 79 (15633, 17869865735574244516, 17870621760297630336, Dch.getD 15 0 / Nat.pow 4 274) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP28 : IG (229376) (237568) := IG_eq (eP_sound 32 896 (F (229375)) 80 (8930, 13457497361056981182, 13458066710646419022, Dch.getD 8 0 / Nat.pow 4 739) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP29 : IG (237568) (245760) := IG_eq (eP_sound 32 928 (F (237567)) 81 (2227, 10134616448870362182, 10135045216534918582, Dch.getD 2 0 / Nat.pow 4 180) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP30 : IG (245760) (253952) := IG_eq (eP_sound 32 960 (F (245759)) 81 (11909, 15265066483872930663, 15265712306725587107, Dch.getD 11 0 / Nat.pow 4 646) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP31 : IG (253952) (262144) := IG_eq (eP_sound 32 992 (F (253951)) 82 (5206, 11495866558981613784, 11496352917383178746, Dch.getD 5 0 / Nat.pow 4 87) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP32 : IG (262144) (270336) := IG_eq (eP_sound 32 1024 (F (262143)) 82 (14887, 17314690123561449745, 17315422660336201068, Dch.getD 14 0 / Nat.pow 4 552) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP33 : IG (270336) (278528) := IG_eq (eP_sound 32 1056 (F (270335)) 83 (8185, 13039955543324207049, 13040507227871169219, Dch.getD 7 0 / Nat.pow 4 1018) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP34 : IG (278528) (286720) := IG_eq (eP_sound 32 1088 (F (278527)) 84 (1482, 9820172681165737326, 9820588145581908036, Dch.getD 1 0 / Nat.pow 4 459) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP35 : IG (286720) (294912) := IG_eq (eP_sound 32 1120 (F (286719)) 84 (11163, 14790815991283663333, 14791441749906247716, Dch.getD 10 0 / Nat.pow 4 924) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP36 : IG (294912) (303104) := IG_eq (eP_sound 32 1152 (F (294911)) 85 (4460, 11138716435587306871, 11139187683952386843, Dch.getD 4 0 / Nat.pow 4 365) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP37 : IG (303104) (311296) := IG_eq (eP_sound 32 1184 (F (303103)) 85 (14142, 16777472318964850503, 16778182127536260625, Dch.getD 13 0 / Nat.pow 4 831) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP38 : IG (311296) (319488) := IG_eq (eP_sound 32 1216 (F (311295)) 86 (7439, 12634834127947662606, 12635368672925109825, Dch.getD 7 0 / Nat.pow 4 272) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP39 : IG (319488) (327680) := IG_eq (eP_sound 32 1248 (F (319487)) 87 (736, 9515082510987000973, 9515485067879694438, Dch.getD 0 0 / Nat.pow 4 737) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP40 : IG (327680) (335872) := IG_eq (eP_sound 32 1280 (F (327679)) 87 (10417, 14331299370306339316, 14331905688048314620, Dch.getD 10 0 / Nat.pow 4 178) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP41 : IG (335872) (344064) := IG_eq (eP_sound 32 1312 (F (335871)) 88 (3715, 10793118752530450555, 10793575379610927605, Dch.getD 3 0 / Nat.pow 4 644) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP42 : IG (344064) (352256) := IG_eq (eP_sound 32 1344 (F (344063)) 88 (13396, 16256234856941484257, 16256922613393764013, Dch.getD 13 0 / Nat.pow 4 85) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP43 : IG (352256) (360448) := IG_eq (eP_sound 32 1376 (F (352255)) 89 (6693, 12242298902811675959, 12242816840706596987, Dch.getD 6 0 / Nat.pow 4 550) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP44 : IG (360448) (368640) := IG_eq (eP_sound 32 1408 (F (360447)) 89 (16375, 18439721681593098100, 18440501815349552983, Dch.getD 15 0 / Nat.pow 4 1016) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP45 : IG (368640) (376832) := IG_eq (eP_sound 32 1440 (F (368639)) 90 (9672, 13886646354295620934, 13887233859995110493, Dch.getD 9 0 / Nat.pow 4 457) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP46 : IG (376832) (385024) := IG_eq (eP_sound 32 1472 (F (376831)) 91 (2969, 10457801386545198469, 10458243827272928571, Dch.getD 2 0 / Nat.pow 4 922) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP47 : IG (385024) (393216) := IG_eq (eP_sound 32 1504 (F (385023)) 91 (12650, 15751191043559066746, 15751857433000818267, Dch.getD 12 0 / Nat.pow 4 363) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP48 : IG (393216) (401408) := IG_eq (eP_sound 32 1536 (F (393215)) 92 (5948, 11862460690701006691, 11862962558688996596, Dch.getD 5 0 / Nat.pow 4 829) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP49 : IG (401408) (409600) := IG_eq (eP_sound 32 1568 (F (401407)) 92 (15629, 17866841956506843760, 17867597853302478648, Dch.getD 15 0 / Nat.pow 4 270) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP50 : IG (409600) (417792) := IG_eq (eP_sound 32 1600 (F (409599)) 93 (8926, 13455220203554954916, 13455789456804140621, Dch.getD 8 0 / Nat.pow 4 735) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP51 : IG (417792) (425984) := IG_eq (eP_sound 32 1632 (F (417791)) 94 (2224, 10133330254708881469, 10133758967958110997, Dch.getD 2 0 / Nat.pow 4 177) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP52 : IG (425984) (434176) := IG_eq (eP_sound 32 1664 (F (425983)) 94 (11905, 15262483465669020663, 15263129179241302424, Dch.getD 11 0 / Nat.pow 4 642) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP53 : IG (434176) (442368) := IG_eq (eP_sound 32 1696 (F (434175)) 95 (5202, 11493921331122767540, 11494407607227107908, Dch.getD 5 0 / Nat.pow 4 83) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sP54 : IG (442368) (443392) := IG_eq (eP_sound 4 1728 (F (442367)) 95 (14883, 17311760286352324611, 17312492699173745876, Dch.getD 14 0 / Nat.pow 4 548) (by norm_num) (by unfold InvS Inv; decide +kernel) (ne_of_blt (by decide +kernel))) (by norm_num) (by norm_num)
theorem sPt : IG 443392 443637 := IG_eq (pieceQ 1732 0 245 95 (16094, 18221806595921644577, 18222577510291966167, Dch.getD 15 0 / Nat.pow 4 735) (by norm_num) (by unfold InvS Inv; decide +kernel) (by decide +kernel)) (by norm_num) (by norm_num)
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
  have := (allGood (t+1) (by omega) (by omega)).2.1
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


end OrcaPrep

namespace B032
open Aeneas Aeneas.Std Aeneas.Std.WP Result orca_whirlpool_math OrcaPrep
theorem loop_spec (k : Nat) : ∀ (bit : Std.I128) (prec : Std.U32) (acc : Std.I128) (r : Std.U128),
    k ≤ 14 → bit.val = 2^(49+k) → prec.val = 14 - k → 0 ≤ acc.val → acc.val + 2^(50+k) ≤ 2^64 →
    2^63 ≤ r.val → r.val < 2^64 →
    math.tick_math.tick_index_from_sqrt_price_loop bit prec acc r ⦃ res => res.val = acc.val + fr k r.val ⦄ := by
  induction k with
  | zero =>
    intro bit prec acc r _ hb hp _ _ _ _
    unfold math.tick_math.tick_index_from_sqrt_price_loop
    rw [ProveLib.loop_unroll]
    simp only [math.tick_math.tick_index_from_sqrt_price_loop.body, math.tick_math.BIT_PRECISION]
    have : (0:Int) < bit.val := by rw [hb]; positivity
    rw [if_pos (by scalar_tac), if_neg (by scalar_tac)]
    simp [fr]
  | succ k ih =>
    intro bit prec acc r hk hb hp ha0 ha1 hr1 hr2
    unfold math.tick_math.tick_index_from_sqrt_price_loop
    rw [ProveLib.loop_unroll]
    dsimp only
    rw [math.tick_math.tick_index_from_sqrt_price_loop.body]
    simp only [math.tick_math.BIT_PRECISION]
    have hrr : r.val * r.val < 2^128 := by have := Nat.mul_lt_mul'' hr2 hr2; omega
    obtain ⟨hb01, hlo, hhi⟩ := step_range r.val hr1 hr2
    have hY : (2:Int)^(49+(k+1)) = 2 * 2^(49+k) := by ring
    have hZ : (2:Int)^(50+(k+1)) = 4 * 2^(49+k) := by ring
    have hW : (2:Int)^(50+k) = 2 * 2^(49+k) := by ring
    have hWn : (2:Nat)^(50+k) = 2 * 2^(49+k) := by ring
    have hYle : (2:Int)^(49+k) ≤ 2^62 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hYpos : (0:Int) < 2^(49+k) := by positivity
    rw [hY] at hb; rw [hZ] at ha1
    simp only [hW] at ih
    have hYZ : (2:Int)^(49+k) = (((2:Nat)^(49+k) : Nat) : Int) := by push_cast; rfl
    rw [hYZ] at hb ha1 hW hYle hYpos
    simp only [hYZ] at ih
    generalize hYN : (2:Nat)^(49+k) = YN at *
    rw [if_pos (by scalar_tac), if_pos (by scalar_tac)]
    have hrr' : r.val * r.val ≤ U128.max := by simp only [U128.max, U128.numBits, UScalarTy.numBits]; omega
    step as ⟨r1, hr1v⟩
    step as ⟨b, hbv, _⟩
    have hb' : b.val = r.val * r.val / 2^127 := by rw [hbv, hr1v, Nat.shiftRight_eq_div_pow]
    step as ⟨i63, hi63⟩
    step as ⟨r2, hr2v, _⟩
    step as ⟨bi, hbi⟩
    have hbiv : bi.val = (b.val : Int) := by
      rw [hbi]; rw [UScalar.hcast_val_eq]
      have : b.val ≤ 1 := by rw [hb']; omega
      simp only [IScalarTy.numBits]; apply Int.bmod_eq_of_le <;> omega
    have hb01' : b.val = 0 ∨ b.val = 1 := by rw [hb']; exact hb01
    have hbit63 : (bit.val : Int) ≤ 2^63 := by rw [hb]; omega
    step as ⟨i2, hi2⟩
    all_goals try (rcases hb01' with h | h <;> rw [hbiv, h] <;> simp [I128.max, I128.min, I128.numBits, IScalarTy.numBits] <;> omega)
    step as ⟨acc1, hacc1⟩
    all_goals try (rcases hb01' with h | h <;> rw [hi2, hbiv, h] <;> simp [I128.max, I128.min, I128.numBits, IScalarTy.numBits] <;> omega)
    step as ⟨bit1, hbit1, _⟩
    step as ⟨prec1, hprec1⟩
    have hbit1v : bit1.val = (YN : Int) := by
      rw [hbit1, hb]; simp [Int.shiftRight_eq_div_pow]
    have hacc1v : acc1.val = acc.val + 2 * (YN : Int) * (b.val : Int) := by
      rw [hacc1, hi2, hbiv, hb]
    have hr2' : r2.val = r.val * r.val / 2^(63 + r.val * r.val / 2^127) := by
      rw [hr2v, hi63, hr1v, Nat.shiftRight_eq_div_pow, hb']
    have H := ih bit1 prec1 acc1 r2 (by omega) hbit1v (by rw [hprec1, hp]; omega)
      (by rw [hacc1v]; rcases hb01' with h | h <;> rw [h] <;> push_cast <;> omega)
      (by rw [hacc1v]; rcases hb01' with h | h <;> rw [h] <;> push_cast <;> omega)
      (by rw [hr2']; exact hlo) (by rw [hr2']; exact hhi)
    unfold math.tick_math.tick_index_from_sqrt_price_loop at H
    refine WP.spec_mono H ?_
    intro res hres
    rw [hres, hacc1v, hr2']
    simp only [fr]
    rw [← hb', hWn]
    push_cast; ring



theorem lz_val (p : Std.U128) (hp : p.val ≠ 0) :
    (core.num.U128.leading_zeros p).val = 127 - Nat.log2 p.val := by
  have hb := p.hBounds
  have hl : Nat.log2 p.val < 128 := by
    rw [Nat.log2_lt hp]; simpa [UScalarTy.numBits] using hb
  unfold core.num.U128.leading_zeros BitVec.leadingZeros
  have h0 : p.bv ≠ 0 := by
    intro h; apply hp; have := congrArg BitVec.toNat h; simpa using this
  simp only [h0, ite_false]
  rw [← Nat.log2_eq_log_two]
  have e : p.bv.toNat = p.val := rfl
  rw [e]
  show (BitVec.ofNat 32 (UScalarTy.U128.numBits - Nat.log2 p.val - 1)).toNat = _
  simp only [BitVec.toNat_ofNat, UScalarTy.numBits]
  rw [Nat.mod_eq_of_lt (by omega)]; omega

theorem try_i32_spec (x : Std.I128) (h1 : -2147483648 ≤ x.val) (h2 : x.val ≤ 2147483647) :
    I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from x ⦃ r => ∃ y : Std.I32, r = .Ok y ∧ y.val = x.val ⦄ := by
  unfold I32.Insts.CoreConvertTryFromI128TryFromIntError.try_from
  have hb := IScalar.tryMkOpt_eq IScalarTy.I32 x.val
  have hin : IScalar.inBounds IScalarTy.I32 x.val := by
    unfold IScalar.inBounds; simp only [IScalarTy.numBits]; omega
  revert hb
  rcases IScalar.tryMkOpt IScalarTy.I32 x.val with _ | y
  · intro hb; exact absurd hin hb
  · intro hb; simp only [WP.spec_ok]; exact ⟨y, rfl, hb.1⟩

theorem tick_spec (p : Std.U128) (hp0 : p.val ≠ 0)
    (hl : -2147483648 ≤ lowm p.val ∧ lowm p.val ≤ 2147483647)
    (hh : -443636 ≤ highm p.val ∧ highm p.val ≤ 443636) :
    math.tick_math.tick_index_from_sqrt_price p ⦃ t => t.val =
      if lowm p.val = highm p.val then lowm p.val
      else if OrcaPrep.F (highm p.val) ≤ p.val then highm p.val else lowm p.val ⦄ := by
  unfold math.tick_math.tick_index_from_sqrt_price
  have hlog : Nat.log2 p.val < 128 := by
    have hb := p.hBounds; rw [Nat.log2_lt hp0]; simpa [UScalarTy.numBits] using hb
  step as ⟨i, hi⟩
  have hiv : i.val = 127 - Nat.log2 p.val := by rw [hi]; exact lz_val p hp0
  step as ⟨i1, hi1⟩
  step as ⟨msb, hmsb⟩
  have hmsbv : msb.val = Nat.log2 p.val := by omega
  step as ⟨i2, hi2⟩
  have hi2v : i2.val = (Nat.log2 p.val : Int) := by
    rw [hi2, UScalar.hcast_val_eq]; simp only [IScalarTy.numBits, hmsbv]; apply Int.bmod_eq_of_le <;> omega
  step as ⟨i3, hi3⟩
  step as ⟨li, hli, _⟩
  have hliv : li.val = ((Nat.log2 p.val : Int) - 64) * 2^32 := by
    rw [hli, hi3, hi2v, Int.shiftLeft_eq]; simp only [I128.size, I128.numBits, IScalarTy.numBits]
    apply Int.bmod_eq_of_le <;> omega
  have hpb := p.hBounds
  have hr : (if msb ≥ 64#u32 then (do let i4 ← msb - 63#u32; Shared0U128.Insts.CoreOpsBitShrU32U128.shr p i4)
      else (do let i4 ← 63#u32 - msb; Shared0U128.Insts.CoreOpsBitShlU32U128.shl p i4))
      ⦃ r => r.val = nrm p.val ⦄ := by
    obtain ⟨l2, u2⟩ := log2_bounds p.val hp0
    split
    · rename_i hge
      have hge' : 64 ≤ Nat.log2 p.val := by have h : (64:Nat) ≤ msb.val := hge; omega
      unfold Shared0U128.Insts.CoreOpsBitShrU32U128.shr
      step as ⟨i4, hi4⟩
      step as ⟨r', hr', _⟩
      rw [hr', hi4, hmsbv, Nat.shiftRight_eq_div_pow]
      simp only [nrm, hge', ite_true]
    · rename_i hlt
      have hlt' : Nat.log2 p.val < 64 := by
        have h : ¬ (64:Nat) ≤ msb.val := hlt; omega
      unfold Shared0U128.Insts.CoreOpsBitShlU32U128.shl
      step as ⟨i4, hi4⟩
      step as ⟨r', hr', _⟩
      rw [hr', hi4, hmsbv, Nat.shiftLeft_eq]
      simp only [nrm, show ¬ (64 ≤ Nat.log2 p.val) by omega, ite_false]
      simp only [U128.size, U128.numBits, UScalarTy.numBits]
      rw [Nat.mod_eq_of_lt]
      calc p.val * 2^(63 - Nat.log2 p.val) < 2^(Nat.log2 p.val + 1) * 2^(63 - Nat.log2 p.val) :=
            Nat.mul_lt_mul_of_pos_right u2 (by positivity)
        _ = 2^64 := by rw [← pow_add]; congr 1; omega
        _ < 2^128 := by norm_num
  apply WP.spec_bind hr
  intro r hrv
  obtain ⟨nl, nu⟩ := nrm_range p.val hp0
  apply WP.spec_bind (loop_spec 14 _ _ _ r (by norm_num) (by decide) (by decide) (by decide) (by decide)
    (by rw [hrv]; exact nl) (by rw [hrv]; exact nu))
  intro fx hfx
  have hfr := fr_lt 14 _ nl nu
  simp only [math.tick_math.LOG_B_2_X32, math.tick_math.LOG_B_P_ERR_MARGIN_LOWER_X64,
    math.tick_math.LOG_B_P_ERR_MARGIN_UPPER_X64]
  step as ⟨f32, hf32, _⟩
  have hf32v : f32.val = ((fr 14 (nrm p.val) / 2^32 : Nat) : Int) := by
    rw [hf32, hfx, hrv, Int.shiftRight_eq_div_pow]; simp
  have hfb : (fr 14 (nrm p.val) / 2^32 : Nat) < 2^32 := by
    apply Nat.div_lt_of_lt_mul; norm_num at hfr ⊢; omega
  step as ⟨l2, hl2⟩
  have hl2v : l2.val = Lm p.val := by rw [hl2, hliv, hf32v]; rfl
  have hLb : -2^39 ≤ Lm p.val ∧ Lm p.val ≤ 2^39 := by
    unfold Lm; constructor <;> push_cast <;> omega
  step as ⟨lb, hlb⟩
  step as ⟨i4, hi4⟩
  step as ⟨i5, hi5, _⟩
  have hi5v : i5.val = lowm p.val := by
    rw [hi5, hi4, hlb, hl2v, Int.shiftRight_eq_div_pow]; simp [lowm, Kb]
  step with try_i32_spec as ⟨r1, lowt, hr1, hlowt⟩
  subst hr1
  step as ⟨tl, htl⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7, _⟩
  have hi7v : i7.val = highm p.val := by
    rw [hi7, hi6, hlb, hl2v, Int.shiftRight_eq_div_pow]; simp [highm, Kb]
  step with try_i32_spec as ⟨r2, hight, hr2, hhight⟩
  subst hr2
  step as ⟨th, hth⟩
  have htlv : tl.val = lowm p.val := by
    simp only [core.result.Result.Ok.injEq] at htl; rw [← htl, hlowt, hi5v]
  have hthv : th.val = highm p.val := by
    simp only [core.result.Result.Ok.injEq] at hth; rw [← hth, hhight, hi7v]
  by_cases heq : lowm p.val = highm p.val
  · have : tl = th := by apply IScalar.eq_of_val_eq; rw [htlv, hthv, heq]
    rw [if_pos this]; simp only [WP.spec_ok, heq, ite_true, hthv, ← this, htlv]
  · have : ¬ tl = th := by intro h; apply heq; rw [← htlv, ← hthv, h]
    rw [if_neg this]
    step with OrcaPrep.sqrt_price_spec as ⟨sp, hsp⟩
    simp only [heq, ite_false]
    split
    · rename_i hle
      have : OrcaPrep.F (highm p.val) ≤ p.val := by rw [← hthv, ← hsp]; exact hle
      simp only [WP.spec_ok, this, ite_true, hthv]
    · rename_i hle
      have : ¬ OrcaPrep.F (highm p.val) ≤ p.val := by rw [← hthv, ← hsp]; exact hle
      simp only [WP.spec_ok, this, ite_false, htlv]

end B032

namespace B032
open Aeneas Aeneas.Std Aeneas.Std.WP Result orca_whirlpool_math OrcaPrep

theorem lowm_mono (p q : Nat) (hp : p ≠ 0) (hpq : p ≤ q) : lowm p ≤ lowm q := by
  unfold lowm Kb
  have := Lm_mono p q hp hpq
  apply Int.ediv_le_ediv (by norm_num); nlinarith

theorem highm_mono (p q : Nat) (hp : p ≠ 0) (hpq : p ≤ q) : highm p ≤ highm q := by
  unfold highm Kb
  have := Lm_mono p q hp hpq
  apply Int.ediv_le_ediv (by norm_num); nlinarith

theorem margin (p : Nat) : highm p ≤ lowm p + 1 ∧ lowm p ≤ highm p := by
  unfold highm lowm Kb
  generalize Lm p * 59543866431248 = x
  norm_num
  constructor <;> omega

theorem F_mono (a b : Int) (ha : -443636 ≤ a) (hb : b ≤ 443636) (hab : a ≤ b) : F a ≤ F b := by
  rcases lt_or_eq_of_le hab with h | h
  · exact (F_strictMono a b ha hb h).le
  · rw [h]

theorem exists_tick (p : Nat) (h1 : F (-443636) ≤ p) (h2 : p ≤ F 443636) :
    ∃ t : Int, -443636 ≤ t ∧ t ≤ 443636 ∧ F t ≤ p ∧ (t < 443636 → p < F (t + 1)) := by
  classical
  let P : Nat → Prop := fun k => F (-443636 + k) ≤ p
  let k := Nat.findGreatest P 887272
  have hk : P k := Nat.findGreatest_spec (P := P) (m := 0) (by omega) (by simpa [P] using h1)
  have hkle : k ≤ 887272 := Nat.findGreatest_le 887272
  refine ⟨-443636 + k, by omega, by omega, hk, fun hlt => ?_⟩
  have hk1 : k + 1 ≤ 887272 := by omega
  have := Nat.findGreatest_is_greatest (P := P) (n := 887272) (k := k + 1) (by omega) hk1
  simp only [P, not_le] at this
  push_cast at this
  rwa [show (-443636 : Int) + (k + 1 : Int) = -443636 + k + 1 by ring] at this

theorem good (t : Int) (h1 : -443636 ≤ t) (h2 : t ≤ 443636) : GoodT t := allGood t h1 (by omega)

theorem F_ne (t : Int) (h1 : -443636 ≤ t) (h2 : t ≤ 443636) : F t ≠ 0 := by
  have := F_mono (-443636) t (by norm_num) h2 h1
  have h0 : F (-443636) = 4295048016 := by decide +kernel
  omega

/-- b-032: for every price between the minimum and maximum sqrt price, `tick_index_from_sqrt_price`
returns the highest valid tick whose price is at or below it. -/
theorem tick_index_correct (p : Std.U128) (h1 : F (-443636) ≤ p.val) (h2 : p.val ≤ F 443636) :
    math.tick_math.tick_index_from_sqrt_price p ⦃ r =>
      -443636 ≤ r.val ∧ r.val ≤ 443636 ∧ F r.val ≤ p.val ∧ (r.val < 443636 → p.val < F (r.val + 1)) ⦄ := by
  obtain ⟨t, ht1, ht2, hFt, hnext⟩ := exists_tick p.val h1 h2
  have hp0 : p.val ≠ 0 := by have := F_ne t ht1 ht2; omega
  have gt := good t ht1 ht2
  obtain ⟨mg1, mg2⟩ := margin p.val
  have hhi : t ≤ highm p.val :=
    le_trans gt.2.2.1 (highm_mono _ _ (F_ne t ht1 ht2) hFt)
  have hlo : lowm p.val ≤ t ∧ (t = 443636 → lowm p.val ≤ t - 1) := by
    rcases lt_or_eq_of_le ht2 with h | h
    · have g1 := good (t+1) (by omega) (by omega)
      have := lowm_mono p.val (F (t+1)) hp0 (hnext h).le
      have e : t + 1 - 1 = t := by ring
      unfold GoodT at g1; rw [e] at g1
      exact ⟨by linarith [g1.2.2.2], fun h' => by omega⟩
    · subst h
      have hpe : p.val = F 443636 := le_antisymm h2 hFt
      rw [hpe]; exact ⟨by linarith [gt.2.2.2], fun _ => gt.2.2.2⟩
  have hl : -2147483648 ≤ lowm p.val ∧ lowm p.val ≤ 2147483647 := ⟨by omega, by omega⟩
  have hh : -443636 ≤ highm p.val ∧ highm p.val ≤ 443636 := by
    constructor
    · omega
    · rcases lt_or_eq_of_le ht2 with h | h
      · omega
      · have := hlo.2 h; omega
  apply WP.spec_mono (tick_spec p hp0 hl hh)
  intro r hr
  have hrt : r.val = t := by
    rw [hr]
    split
    · rename_i heq; omega
    · rename_i hne
      split
      · rename_i hle
        by_contra hc
        have hgt : t + 1 ≤ highm p.val := by omega
        have ht' : t < 443636 := by omega
        have := F_mono (t+1) (highm p.val) (by omega) hh.2 hgt
        have := hnext ht'
        omega
      · rename_i hle
        have hne' : highm p.val ≠ t := by intro h; apply hle; rw [h]; exact hFt
        omega
  rw [hrt]
  exact ⟨ht1, ht2, hFt, hnext⟩

/-- The same fact stated as "highest tick at or below the price". -/
theorem tick_index_highest (p : Std.U128) (h1 : F (-443636) ≤ p.val) (h2 : p.val ≤ F 443636) :
    math.tick_math.tick_index_from_sqrt_price p ⦃ r =>
      F r.val ≤ p.val ∧ ∀ t' : Int, -443636 ≤ t' → t' ≤ 443636 → F t' ≤ p.val → t' ≤ r.val ⦄ := by
  apply WP.spec_mono (tick_index_correct p h1 h2)
  intro r ⟨r1, r2, r3, r4⟩
  refine ⟨r3, fun t' h1' h2' h3' => ?_⟩
  by_contra hc
  have hr : r.val < 443636 := by omega
  have := F_mono (r.val + 1) t' (by omega) h2' (by omega)
  have := r4 hr
  omega

end B032

namespace B032
open Aeneas Aeneas.Std Aeneas.Std.WP Result orca_whirlpool_math OrcaPrep

theorem spec_exists {α : Type} {m : Result α} {p : α → Prop} (h : WP.spec m p) : ∃ r, m = ok r ∧ p r := by
  cases m <;> simp_all

theorem min_eq : math.tick_math.MIN_SQRT_PRICE_X64.val = F (-443636) := by
  rw [show F (-443636) = 4295048016 by decide +kernel]; (first | (unfold math.tick_math.MIN_SQRT_PRICE_X64; simp) | (unfold math.tick_math.MAX_SQRT_PRICE_X64; simp))
theorem max_eq : math.tick_math.MAX_SQRT_PRICE_X64.val = F 443636 := by
  rw [show F 443636 = 79226673515401279992447579055 by decide +kernel]; (first | (unfold math.tick_math.MIN_SQRT_PRICE_X64; simp) | (unfold math.tick_math.MAX_SQRT_PRICE_X64; simp))

end B032

open Aeneas Aeneas.Std orca_whirlpool_math in
theorem tick_index_from_sqrt_price_highest (p : Std.U128)
    (h1 : math.tick_math.MIN_SQRT_PRICE_X64.val ≤ p.val) (h2 : p.val ≤ math.tick_math.MAX_SQRT_PRICE_X64.val) :
    ∃ t s, math.tick_math.tick_index_from_sqrt_price p = Result.ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      math.tick_math.sqrt_price_from_tick_index t = Result.ok s ∧ s.val ≤ p.val ∧
      ∀ (t' : Std.I32) (s' : Std.U128), t.val < t'.val → t'.val ≤ 443636 →
        math.tick_math.sqrt_price_from_tick_index t' = Result.ok s' → p.val < s'.val := by
  rw [B032.min_eq] at h1
  rw [B032.max_eq] at h2
  obtain ⟨r, hr, r1, r2, r3, r4⟩ := B032.spec_exists (B032.tick_index_correct p h1 h2)
  obtain ⟨s, hs, hsv⟩ := B032.spec_exists (OrcaPrep.sqrt_price_spec r r1 r2)
  refine ⟨r, s, hr, r1, r2, hs, by rw [hsv]; exact r3, ?_⟩
  intro t' s' ht hle hs'
  have s2 := OrcaPrep.sqrt_price_spec t' (by omega) hle
  rw [hs', Aeneas.Std.WP.spec_ok] at s2
  rw [s2]
  have a1 := r4 (by omega)
  have a2 := B032.F_mono (r.val + 1) t'.val (by omega) hle (by omega)
  omega

theorem orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price_spec
    (p : Aeneas.Std.U128) (hlo : 4295048016 ≤ p.val) (hhi : p.val ≤ 79226673515401279992447579055) :
    ∃ t : Aeneas.Std.I32,
      orca_whirlpool_math.math.tick_math.tick_index_from_sqrt_price p = Aeneas.Std.Result.ok t ∧
      -443636 ≤ t.val ∧ t.val ≤ 443636 ∧
      (∃ q : Aeneas.Std.U128,
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t = Aeneas.Std.Result.ok q ∧
        q.val ≤ p.val) ∧
      ∀ (t' : Aeneas.Std.I32) (q' : Aeneas.Std.U128), t.val < t'.val → t'.val ≤ 443636 →
        orca_whirlpool_math.math.tick_math.sqrt_price_from_tick_index t' = Aeneas.Std.Result.ok q' →
        p.val < q'.val := by
  have h1 : orca_whirlpool_math.math.tick_math.MIN_SQRT_PRICE_X64.val ≤ p.val := by
    rw [B032.min_eq, show OrcaPrep.F (-443636) = 4295048016 by decide +kernel]; exact hlo
  have h2 : p.val ≤ orca_whirlpool_math.math.tick_math.MAX_SQRT_PRICE_X64.val := by
    rw [B032.max_eq, show OrcaPrep.F 443636 = 79226673515401279992447579055 by decide +kernel]; exact hhi
  obtain ⟨t, s, a, b, c, d, e, f⟩ := tick_index_from_sqrt_price_highest p h1 h2
  exact ⟨t, a, b, c, ⟨s, d, e⟩, f⟩
