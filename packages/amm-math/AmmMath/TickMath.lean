/-!
# AmmMath.TickMath

`get_sqrt_price_at_tick` from Raydium CLMM, `programs/amm/src/libraries/tick_math.rs`
at commit `6d7a0f82d2f293c553c69aaf943377367c6c4cc6`:
https://github.com/raydium-io/raydium-clmm/blob/6d7a0f82d2f293c553c69aaf943377367c6c4cc6/programs/amm/src/libraries/tick_math.rs

Constants and magic factors are copied verbatim from that file. The algorithm
seeds a Q64.64 ratio from bit 0 of `|tick|`, multiplies by one factor per set
bit 1..18 and shifts right by 64 after each product, then for positive ticks
returns `u128::MAX / ratio`.

What is proven here: the three anchor values, that the ratio is never zero
and never above `2^64` for any tick (so the positive-tick division never divides
by zero and the result fits in `u128`), and that every factor step is monotone
and non-increasing. Whole-function monotonicity (`tick < tick'` implies a smaller
price) is NOT proven in Lean; it is checked exhaustively in JavaScript over all
887,273 ticks.
-/

namespace AmmMath.TickMath

def MIN_TICK : Int := -443636
def MAX_TICK : Int := 443636
def MIN_SQRT_PRICE_X64 : Nat := 4295048016
def MAX_SQRT_PRICE_X64 : Nat := 79226673521066979257578248091
def Q64 : Nat := 2 ^ 64
def U128_MAX : Nat := 2 ^ 128 - 1

/-- Factor for bit 0 of `|tick|` (`i = 0`). -/
def BIT0_FACTOR : Nat := 0xfffcb933bd6fb800

/-- `(bit, factor)` for `i = 1 .. 18`, verbatim. -/
def FACTORS : List (Nat × Nat) :=
  [(1, 0xfff97272373d4000), (2, 0xfff2e50f5f657000), (3, 0xffe5caca7e10f000),
   (4, 0xffcb9843d60f7000), (5, 0xff973b41fa98e800), (6, 0xff2ea16466c9b000),
   (7, 0xfe5dee046a9a3800), (8, 0xfcbe86c7900bb000), (9, 0xf987a7253ac65800),
   (10, 0xf3392b0822bb6000), (11, 0xe7159475a2caf000), (12, 0xd097f3bdfd2f2000),
   (13, 0xa9f746462d9f8000), (14, 0x70d869a156f31c00), (15, 0x31be135f97ed3200),
   (16, 0x9aa508b5b85a500), (17, 0x5d6af8dedc582c), (18, 0x2216e584f5fa)]

/-- `(ratio * factor) >> 64`. -/
def mulShift (r c : Nat) : Nat := r * c / Q64

/-- Apply the factor for every set bit of `a`, in order. -/
def applyBits (a : Nat) : List (Nat × Nat) → Nat → Nat
  | [], r => r
  | (i, c) :: rest, r => applyBits a rest (if a.testBit i then mulShift r c else r)

/-- The ratio for `|tick| = a`, before the positive-tick inversion. -/
def ratioAtAbsTick (a : Nat) : Nat :=
  applyBits a FACTORS (if a.testBit 0 then BIT0_FACTOR else Q64)

/-- `get_sqrt_price_at_tick` for a tick in `[MIN_TICK, MAX_TICK]` (the program
rejects others with `TickUpperOverflow`). -/
def sqrtPriceAtTick (t : Int) : Nat :=
  if 0 < t then U128_MAX / ratioAtAbsTick t.natAbs else ratioAtAbsTick t.natAbs

/-- Every factor applied, the smallest ratio any set of bits can reach. -/
def applyAll : List (Nat × Nat) → Nat → Nat
  | [], r => r
  | (_, c) :: rest, r => applyAll rest (mulShift r c)

private theorem factors_le : ∀ p ∈ FACTORS, p.2 ≤ Q64 := by
  intro p hp
  simp only [FACTORS, List.mem_cons, List.not_mem_nil, or_false] at hp
  unfold Q64
  rcases hp with h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h | h <;>
    (subst h; simp only; omega)

private theorem mulShift_le_self (r c : Nat) (hc : c ≤ Q64) : mulShift r c ≤ r :=
  Nat.div_le_of_le_mul (by rw [Nat.mul_comm Q64 r]; exact Nat.mul_le_mul_left r hc)

private theorem mulShift_mono (r r' c : Nat) (h : r ≤ r') : mulShift r c ≤ mulShift r' c :=
  Nat.div_le_div_right (Nat.mul_le_mul_right c h)

private theorem applyBits_ge (a : Nat) (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64)
    (r r' : Nat) (h : r' ≤ r) : applyAll l r' ≤ applyBits a l r := by
  induction l generalizing r r' with
  | nil => exact h
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    have hrest : ∀ q ∈ rest, q.2 ≤ Q64 := fun q hq => hl q (List.mem_cons_of_mem _ hq)
    simp only [applyAll, applyBits]
    apply ih hrest
    split
    · exact mulShift_mono _ _ _ h
    · exact Nat.le_trans (mulShift_le_self _ _ hc) h

private theorem applyBits_le (a : Nat) (l : List (Nat × Nat)) (hl : ∀ p ∈ l, p.2 ≤ Q64)
    (r : Nat) : applyBits a l r ≤ r := by
  induction l generalizing r with
  | nil => exact Nat.le_refl _
  | cons p rest ih =>
    obtain ⟨i, c⟩ := p
    have hc : c ≤ Q64 := hl (i, c) (List.mem_cons_self ..)
    simp only [applyBits]
    refine Nat.le_trans (ih (fun q hq => hl q (List.mem_cons_of_mem _ hq)) _) ?_
    split
    · exact mulShift_le_self _ _ hc
    · exact Nat.le_refl _

/-- Raydium's anchor values: the extreme ticks give `MIN_SQRT_PRICE_X64` and
`MAX_SQRT_PRICE_X64`, and tick 0 gives `2^64` (price 1.0). -/
theorem sqrt_price_at_extreme_ticks :
    sqrtPriceAtTick MIN_TICK = MIN_SQRT_PRICE_X64 ∧
    sqrtPriceAtTick 0 = Q64 ∧
    sqrtPriceAtTick MAX_TICK = MAX_SQRT_PRICE_X64 := by
  refine ⟨rfl, rfl, rfl⟩

/-- For every tick the ratio is positive and at most `2^64`, so the positive-tick
`u128::MAX / ratio` never divides by zero and the result fits in `u128`;
non-positive ticks give a sqrt price of at most 1.0 and positive ticks at least
`2^64 - 1`. -/
theorem sqrt_price_at_tick_well_defined (t : Int) :
    0 < ratioAtAbsTick t.natAbs ∧ ratioAtAbsTick t.natAbs ≤ Q64 ∧
    sqrtPriceAtTick t ≤ U128_MAX ∧
    (t ≤ 0 → sqrtPriceAtTick t ≤ Q64) ∧
    (0 < t → Q64 - 1 ≤ sqrtPriceAtTick t) := by
  have hinit : BIT0_FACTOR ≤ (if t.natAbs.testBit 0 then BIT0_FACTOR else Q64) := by
    split
    · exact Nat.le_refl _
    · unfold BIT0_FACTOR Q64; omega
  have hinit' : (if t.natAbs.testBit 0 then BIT0_FACTOR else Q64) ≤ Q64 := by
    split
    · unfold BIT0_FACTOR Q64; omega
    · exact Nat.le_refl _
  have hall : applyAll FACTORS BIT0_FACTOR = 76162531 := rfl
  have hpos : 0 < ratioAtAbsTick t.natAbs := by
    have := applyBits_ge t.natAbs FACTORS factors_le _ _ hinit
    unfold ratioAtAbsTick; omega
  have hle : ratioAtAbsTick t.natAbs ≤ Q64 :=
    Nat.le_trans (applyBits_le _ _ factors_le _) hinit'
  refine ⟨hpos, hle, ?_, ?_, ?_⟩
  · unfold sqrtPriceAtTick
    split
    · exact Nat.div_le_self _ _
    · unfold Q64 at hle; unfold U128_MAX; omega
  · intro ht
    unfold sqrtPriceAtTick
    rw [ite_eq_right (by omega)]
    exact hle
  · intro ht
    unfold sqrtPriceAtTick
    rw [ite_eq_left ht]
    apply (Nat.le_div_iff_mul_le hpos).2
    have : (Q64 - 1) * ratioAtAbsTick t.natAbs ≤ (Q64 - 1) * Q64 := Nat.mul_le_mul_left _ hle
    unfold Q64 at this ⊢; unfold U128_MAX
    omega

/-- Each factor step `r ↦ (r * c) >> 64` is monotone in `r` and never increases
it. This is a per-step fact; it is not whole-function monotonicity in the tick. -/
theorem tick_factor_steps_monotone :
    ∀ p ∈ FACTORS, ∀ r r' : Nat, r ≤ r' →
      mulShift r p.2 ≤ mulShift r' p.2 ∧ mulShift r' p.2 ≤ r' :=
  fun p hp _ _ h => ⟨mulShift_mono _ _ _ h, mulShift_le_self _ _ (factors_le p hp)⟩

end AmmMath.TickMath
