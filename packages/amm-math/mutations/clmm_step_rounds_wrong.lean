-- Deliberate exploit mutation: clmm_step_rounds_wrong
-- Bug: Zero-for-one swap step rounds the token-1 output up, paying the trader rounding dust on every step.
-- Only difference from AmmMath/ClmmStep.lean, one line:
--   was: amount1Delta L pa pb false)
--   now: amount1Delta L pa pb true)
-- Counterexample: pa = 1, pb = 2, L = 1: output ceil(1 / 2^64) = 1, and 1 * 2^64 > 1 * 1.
-- Expected result: Lean 4 REJECTS `swap_step_amount_out_rounds_down`.
-- END MUTATION HEADER
import AmmMath.SqrtPrice

/-!
# AmmMath.ClmmStep

The rounding core of one Raydium CLMM swap step, pinned to
`raydium-io/raydium-clmm` at commit `6d7a0f82d2f293c553c69aaf943377367c6c4cc6`:

* `liquidity_math.rs::get_delta_amounts_for_swap` (input rounds up, output down)
* `sqrt_price_math.rs::get_next_sqrt_price_from_input`
  (`get_next_sqrt_price_from_amount_0_rounding_up`,
  `get_next_sqrt_price_from_amount_1_rounding_down`)

For a `u64` amount and `u128` price and liquidity, `amount * sqrt_price` is
below `2^192` and `(L << 64) + amount * sqrt_price` below `2^193`, so the
token-0 path always takes the first `U256` branch modelled here; the
alternate `L / (L / sqrtP + amount)` branch is unreachable for those widths.

`compute_swap`'s fee arithmetic and its choice between reaching the target
price and stopping short are not modelled; these are the functions it calls.
-/

namespace AmmMath.ClmmStep

open AmmMath.SqrtPrice

/-- `get_delta_amounts_for_swap` between two sqrt prices: `(amountIn, amountOut)`.
Zero-for-one pays token 0 in (rounded up) and token 1 out (rounded down). -/
def deltaAmountsForSwap (pa pb L : Nat) (zeroForOne : Bool) : Nat × Nat :=
  if zeroForOne then
    (amount0Delta L pa pb true,
     amount1Delta L pa pb true)
  else
    (amount1Delta L pa pb true,
     amount0Delta L pa pb false)

/-- `get_next_sqrt_price_from_input`: token 0 in moves the price down and rounds
it up; token 1 in moves it up and rounds it down. -/
def nextSqrtPriceFromInput (P L amountIn : Nat) (zeroForOne : Bool) : Nat :=
  if amountIn = 0 then P
  else if zeroForOne then mulDivCeil (L * Q64) P (L * Q64 + amountIn * P)
  else P + amountIn * Q64 / L

private theorem ceil_ge (a b d : Nat) (hd : 0 < d) : a * b ≤ mulDivCeil a b d * d := by
  unfold mulDivCeil
  have h := Nat.lt_mul_div_succ (a * b + d - 1) hd
  generalize (a * b + d - 1) / d = q at h ⊢
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm d q] at h
  omega

private theorem ceil_le_of_le_mul (a b d k : Nat) (h : a * b ≤ k * d) : mulDivCeil a b d ≤ k := by
  unfold mulDivCeil
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · apply Nat.le_of_lt_succ
    rw [Nat.div_lt_iff_lt_mul hd, Nat.succ_mul]
    omega

private theorem pred_div_self (d : Nat) : (d - 1) / d = 0 := by
  rcases Nat.eq_zero_or_pos d with h | h
  · simp [h]
  · exact Nat.div_eq_of_lt (by omega)

private theorem q64_pos : 0 < Q64 := by unfold Q64; omega

/-- The input charged for a step is at least the real-valued input needed to
move between the two prices (`pa <= pb`). -/
theorem swap_step_amount_in_rounds_up (pa pb L : Nat) (zeroForOne : Bool)
    (hpa : 0 < pa) (hab : pa ≤ pb) :
    (zeroForOne = true →
      L * Q64 * (pb - pa) ≤ (deltaAmountsForSwap pa pb L zeroForOne).1 * (pa * pb)) ∧
    (zeroForOne = false →
      L * (pb - pa) ≤ (deltaAmountsForSwap pa pb L zeroForOne).1 * Q64) := by
  constructor
  · rintro rfl
    simp only [deltaAmountsForSwap, amount0Delta, mulDivR, ↓reduceIte,
      Nat.min_eq_left hab, Nat.max_eq_right hab]
    exact ceil_ge _ _ _ (Nat.mul_pos hpa (by omega))
  · rintro rfl
    simp only [deltaAmountsForSwap, amount1Delta, mulDivR, Bool.false_eq_true, ↓reduceIte,
      Nat.min_eq_left hab, Nat.max_eq_right hab]
    exact ceil_ge _ _ _ q64_pos

/-- The output paid for a step is at most the real-valued output between the
two prices (`pa <= pb`). -/
theorem swap_step_amount_out_rounds_down (pa pb L : Nat) (zeroForOne : Bool) (hab : pa ≤ pb) :
    (zeroForOne = true →
      (deltaAmountsForSwap pa pb L zeroForOne).2 * Q64 ≤ L * (pb - pa)) ∧
    (zeroForOne = false →
      (deltaAmountsForSwap pa pb L zeroForOne).2 * (pa * pb) ≤ L * Q64 * (pb - pa)) := by
  constructor
  · rintro rfl
    simp only [deltaAmountsForSwap, amount1Delta, mulDivR, Bool.false_eq_true, ↓reduceIte,
      mulDivFloor, Nat.min_eq_left hab, Nat.max_eq_right hab]
    exact Nat.div_mul_le_self _ _
  · rintro rfl
    simp only [deltaAmountsForSwap, amount0Delta, mulDivR, Bool.false_eq_true, ↓reduceIte,
      mulDivFloor, Nat.min_eq_left hab, Nat.max_eq_right hab]
    exact Nat.div_mul_le_self _ _

/-- The next sqrt price after an input rounds toward the current price, so the
price moves no further than the input pays for: zero-for-one rounds the falling
price up, one-for-zero rounds the rising price down. -/
theorem swap_step_next_sqrt_price_favors_pool (P L amountIn : Nat) (zeroForOne : Bool) :
    (zeroForOne = true →
      L * Q64 * P ≤ nextSqrtPriceFromInput P L amountIn zeroForOne * (L * Q64 + amountIn * P)) ∧
    (zeroForOne = false →
      P ≤ nextSqrtPriceFromInput P L amountIn zeroForOne ∧
      (nextSqrtPriceFromInput P L amountIn zeroForOne - P) * L ≤ amountIn * Q64) := by
  constructor
  · rintro rfl
    unfold nextSqrtPriceFromInput
    split
    · subst amountIn; simp [Nat.mul_comm]
    · rename_i ha
      have hd : 0 < L * Q64 + amountIn * P ∨ L * Q64 + amountIn * P = 0 := by omega
      rcases hd with hd | hd
      · simpa using ceil_ge (L * Q64) P _ hd
      · have : L * Q64 = 0 := by omega
        rw [this]; simp
  · rintro rfl
    unfold nextSqrtPriceFromInput
    split
    · simp
    · simp only [Bool.false_eq_true, ↓reduceIte]
      refine ⟨Nat.le_add_right _ _, ?_⟩
      rw [Nat.add_sub_cancel_left, Nat.mul_comm]
      exact Nat.mul_div_le _ _

/-- A step that stops short of its target charges no more than the input it was
given: the input recomputed between the current price and the rounded next
price is at most `amountIn`, in both directions. -/
theorem swap_step_input_within_budget (P L amountIn : Nat) (zeroForOne : Bool) :
    (deltaAmountsForSwap (nextSqrtPriceFromInput P L amountIn zeroForOne) P L zeroForOne).1
      ≤ amountIn := by
  cases zeroForOne
  · -- token 1 in: next = P + floor(amountIn * 2^64 / L) >= P
    simp only [deltaAmountsForSwap, amount1Delta, mulDivR, Bool.false_eq_true, ↓reduceIte]
    unfold nextSqrtPriceFromInput
    split
    · simp [mulDivCeil, pred_div_self]
    · simp only [Bool.false_eq_true, ↓reduceIte]
      have hle : P ≤ P + amountIn * Q64 / L := Nat.le_add_right _ _
      rw [Nat.max_eq_left hle, Nat.min_eq_right hle, Nat.add_sub_cancel_left]
      apply ceil_le_of_le_mul
      exact Nat.mul_div_le _ _
  · -- token 0 in: next = ceil(N * P / (N + amountIn * P)) <= P
    simp only [deltaAmountsForSwap, amount0Delta, mulDivR, ↓reduceIte]
    unfold nextSqrtPriceFromInput
    split
    · simp [mulDivCeil, pred_div_self]
    · simp only [↓reduceIte]
      generalize hN : L * Q64 = N
      have hge : N * P ≤ mulDivCeil N P (N + amountIn * P) * (N + amountIn * P) ∨
          N + amountIn * P = 0 := by
        rcases Nat.eq_zero_or_pos (N + amountIn * P) with h | h
        · exact Or.inr h
        · exact Or.inl (ceil_ge _ _ _ h)
      have hle : mulDivCeil N P (N + amountIn * P) ≤ P := by
        apply ceil_le_of_le_mul
        exact Nat.mul_le_mul_left _ (Nat.le_add_right _ _) |> fun h => by
          rw [Nat.mul_comm N P]; exact h
      generalize mulDivCeil N P (N + amountIn * P) = n at hge hle ⊢
      rw [Nat.max_eq_right hle, Nat.min_eq_left hle]
      apply ceil_le_of_le_mul
      rcases hge with hge | h0
      · -- N * (P - n) <= amountIn * (n * P)  from  N * P <= n * (N + amountIn * P)
        rw [Nat.mul_sub]
        have : N * n ≤ N * P := Nat.mul_le_mul_left _ hle
        rw [Nat.mul_add] at hge
        have e : n * (amountIn * P) = amountIn * (n * P) := by
          rw [← Nat.mul_assoc, Nat.mul_comm n amountIn, Nat.mul_assoc]
        rw [Nat.mul_comm n N] at hge
        omega
      · have : N = 0 := by omega
        subst this; simp

end AmmMath.ClmmStep
