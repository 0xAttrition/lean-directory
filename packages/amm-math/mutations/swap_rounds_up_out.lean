-- Deliberate exploit mutation: swap_rounds_up_out
-- Bug: Exact-in output uses ceiling division, paying the trader the rounding dust.
-- Only difference from AmmMath/ConstantProduct.lean, one line:
--   was: amountInLessFee amountIn feeRate * y / (x + amountInLessFee amountIn feeRate)
--   now: ceilDiv (amountInLessFee amountIn feeRate * y) (x + amountInLessFee amountIn feeRate)
-- Counterexample: x = y = 10, amountIn = 1, feeRate = 0: output ceil(10 / 11) = 1, and 1 * 11 > 1 * 10.
-- Expected result: Lean 4 REJECTS `swap_out_rounds_down`.
-- END MUTATION HEADER
/-!
# AmmMath.ConstantProduct

Constant-product (`x * y = k`) swap and LP-share maths, pinned to one deployed
Solana CPMM: Raydium CP-Swap at commit
`3d69122790e97cd6aff24e8ba95940793773f58c` (2026-11-01).

* `programs/cp-swap/src/curve/constant_product.rs` (curve and LP conversion)
* `programs/cp-swap/src/curve/fees.rs` (trade fee, `FEE_RATE_DENOMINATOR_VALUE`)
* `programs/cp-swap/src/curve/calculator.rs` (`swap_base_input`, `swap_base_output`)
* `programs/cp-swap/src/instructions/{deposit,withdraw}.rs` (zero-amount rejection)

https://github.com/raydium-io/raydium-cp-swap/tree/3d69122790e97cd6aff24e8ba95940793773f58c

Every rounding step matches that source: the trade fee rounds up, exact-in
output rounds down, exact-out input rounds up twice (curve, then fee gross-up),
deposits charge the ceiling of the LP share, withdrawals pay the floor.

Modelled with the creator fee rate at 0. Protocol and fund fees are carved out
of the trade fee and do not change any amount below. Token-2022 transfer fees
are applied by the program outside these functions and are not modelled.
-/

namespace AmmMath.ConstantProduct

/-- Raydium `FEE_RATE_DENOMINATOR_VALUE`: fee rates are in millionths
(`2500` is 0.25%; a fee of `b` basis points is rate `b * 100`). -/
def FEE_DENOM : Nat := 1000000

def U64_LIMIT : Nat := 2 ^ 64
def U128_LIMIT : Nat := 2 ^ 128

/-- `ceil(n / d)` exactly as `fees.rs::ceil_div` computes it: `(n + d - 1) / d`. -/
def ceilDiv (n d : Nat) : Nat := (n + d - 1) / d

/-- `Fees::trading_fee`: the trade fee on the input, rounded up. -/
def tradeFee (amountIn feeRate : Nat) : Nat := ceilDiv (amountIn * feeRate) FEE_DENOM

/-- Input that reaches the curve after the trade fee (`input_amount_less_fees`). -/
def amountInLessFee (amountIn feeRate : Nat) : Nat := amountIn - tradeFee amountIn feeRate

/-- `swap_base_input`: exact-in output, `floor(n * y / (x + n))` with `n` the
input after fees. `x` is the input vault, `y` the output vault. -/
def swapOut (x y amountIn feeRate : Nat) : Nat :=
  ceilDiv (amountInLessFee amountIn feeRate * y) (x + amountInLessFee amountIn feeRate)

/-- `swap_base_output_without_fees`: curve input for exact output `dy`,
`ceil(x * dy / (y - dy))`. -/
def swapInBeforeFee (x y dy : Nat) : Nat := ceilDiv (x * dy) (y - dy)

/-- `swap_base_output`: total input charged for exact output `dy`, the curve
input grossed up by the fee with `calculate_pre_fee_amount` (rounded up).
At `feeRate = 0` this equals `swapInBeforeFee`, matching the source's
`trade_fee_rate == 0` branch. -/
def swapInExactOut (x y dy feeRate : Nat) : Nat :=
  ceilDiv (swapInBeforeFee x y dy * FEE_DENOM) (FEE_DENOM - feeRate)

/-- Pool reserves net of protocol/fund fees (`vault_amount_without_fee`) and LP supply. -/
structure Pool where
  x : Nat
  y : Nat
  supply : Nat

/-- `lp_tokens_to_trading_tokens` with `RoundDirection::Floor`. -/
def lpToTokensFloor (lp supply vault : Nat) : Nat := lp * vault / supply

/-- `lp_tokens_to_trading_tokens` with `RoundDirection::Ceiling`, including the
source's rule that a floor of `0` is not bumped to `1`. -/
def lpToTokensCeil (lp supply vault : Nat) : Nat :=
  if lp * vault % supply ≠ 0 ∧ lp * vault / supply ≠ 0 then lp * vault / supply + 1
  else lp * vault / supply

/-- `deposit`: mint `lp` shares, charging the ceiling of their value in each
token. Zero amounts are rejected (`ZeroTradingTokens`). -/
def deposit (p : Pool) (lp : Nat) : Option (Pool × Nat × Nat) :=
  if lp = 0 ∨ p.supply = 0 then none
  else
    let a0 := lpToTokensCeil lp p.supply p.x
    let a1 := lpToTokensCeil lp p.supply p.y
    if a0 = 0 ∨ a1 = 0 then none
    else some (⟨p.x + a0, p.y + a1, p.supply + lp⟩, a0, a1)

/-- `withdraw`: burn `lp` shares, paying the floor of their value in each token.
Zero amounts are rejected; burning more than the supply is impossible. -/
def withdraw (p : Pool) (lp : Nat) : Option (Pool × Nat × Nat) :=
  if lp = 0 ∨ p.supply < lp then none
  else
    let a0 := lpToTokensFloor lp p.supply p.x
    let a1 := lpToTokensFloor lp p.supply p.y
    if a0 = 0 ∨ a1 = 0 then none
    else some (⟨p.x - a0, p.y - a1, p.supply - lp⟩, a0, a1)

/-! ## Checked machine arithmetic (`u128` with `u64` inputs and output) -/

def chkMul (a b : Nat) : Option Nat := if a * b < U128_LIMIT then some (a * b) else none
def chkAdd (a b : Nat) : Option Nat := if a + b < U128_LIMIT then some (a + b) else none
def chkSub (a b : Nat) : Option Nat := if b ≤ a then some (a - b) else none
def chkDiv (a b : Nat) : Option Nat := if b = 0 then none else some (a / b)

/-- `swap_base_input` as the program executes it: `u64` arguments widened to
`u128`, every `checked_*` step returning `none` on overflow, underflow or
division by zero, and the output narrowed back to `u64`. -/
def swapOutChecked (x y amountIn feeRate : Nat) : Option Nat :=
  if x < U64_LIMIT ∧ y < U64_LIMIT ∧ amountIn < U64_LIMIT ∧ feeRate < U64_LIMIT then
    (chkMul amountIn feeRate).bind fun m =>
    (chkAdd m FEE_DENOM).bind fun m1 =>
    (chkSub m1 1).bind fun m2 =>
    (chkDiv m2 FEE_DENOM).bind fun fee =>
    (chkSub amountIn fee).bind fun n =>
    (chkMul n y).bind fun num =>
    (chkAdd x n).bind fun den =>
    (chkDiv num den).bind fun out =>
    if out < U64_LIMIT then some out else none
  else none

/-! ## Private helper lemmas -/

private theorem chkMul_ok {a b : Nat} (h : a * b < U128_LIMIT) : chkMul a b = some (a * b) := by
  simp [chkMul, h]
private theorem chkAdd_ok {a b : Nat} (h : a + b < U128_LIMIT) : chkAdd a b = some (a + b) := by
  simp [chkAdd, h]
private theorem chkSub_ok {a b : Nat} (h : b ≤ a) : chkSub a b = some (a - b) := by
  simp [chkSub, h]
private theorem chkDiv_ok {a b : Nat} (h : b ≠ 0) : chkDiv a b = some (a / b) := by
  simp [chkDiv, h]

private theorem ceilDiv_mul_ge (n d : Nat) (hd : 0 < d) : n ≤ ceilDiv n d * d := by
  unfold ceilDiv
  have h := Nat.lt_mul_div_succ (n + d - 1) hd
  generalize (n + d - 1) / d = q at h ⊢
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm] at h
  omega

private theorem ceilDiv_mul_lt (n d : Nat) (hd : 0 < d) : ceilDiv n d * d < n + d := by
  unfold ceilDiv
  have h := Nat.div_mul_le_self (n + d - 1) d
  omega

private theorem swapOut_le (x y a r : Nat) : swapOut x y a r ≤ y := by
  unfold swapOut
  apply Nat.div_le_of_le_mul
  exact Nat.mul_le_mul_right y (Nat.le_add_left _ x)

private theorem tradeFee_le (a r : Nat) (hr : r ≤ FEE_DENOM) : tradeFee a r ≤ a := by
  have h := ceilDiv_mul_lt (a * r) FEE_DENOM (by unfold FEE_DENOM; omega)
  have h2 : a * r ≤ a * FEE_DENOM := Nat.mul_le_mul_left _ hr
  unfold tradeFee
  generalize ceilDiv (a * r) FEE_DENOM = f at h ⊢
  refine Nat.le_of_not_lt fun hc => ?_
  have h3 : (a + 1) * FEE_DENOM ≤ f * FEE_DENOM := Nat.mul_le_mul_right _ (by omega)
  rw [Nat.add_mul, Nat.one_mul] at h3
  omega

/-! ## Exact-in swaps -/

/-- The pool never pays out its whole output reserve. -/
theorem swap_out_lt_reserve (x y amountIn feeRate : Nat) (hx : 0 < x) (hy : 0 < y) :
    swapOut x y amountIn feeRate < y := by
  unfold swapOut
  generalize amountInLessFee amountIn feeRate = n
  rw [Nat.div_lt_iff_lt_mul (by omega), Nat.mul_add]
  have : 0 < y * x := Nat.mul_pos hy hx
  rw [Nat.mul_comm n y]
  omega

/-- Exact-in output rounds down: the pool pays at most the real-valued curve
output, and the trade fee it keeps is at least the real-valued fee. -/
theorem swap_out_rounds_down (x y amountIn feeRate : Nat) :
    amountIn * feeRate ≤ tradeFee amountIn feeRate * FEE_DENOM ∧
    swapOut x y amountIn feeRate * (x + amountInLessFee amountIn feeRate) ≤
      amountInLessFee amountIn feeRate * y :=
  ⟨ceilDiv_mul_ge _ _ (by unfold FEE_DENOM; omega), Nat.div_mul_le_self _ _⟩

private theorem swapOut_mul_le (x y a r : Nat) :
    swapOut x y a r * (x + amountInLessFee a r) ≤ amountInLessFee a r * y :=
  (swap_out_rounds_down x y a r).2

/-- `k` never decreases across an exact-in swap, measured on the vault
amounts Raydium itself compares (`constant_after >= constant_before`), which
exclude the trade fee. Keeping the LP share of the fee only adds to `x`. -/
theorem swap_k_nondecreasing (x y amountIn feeRate : Nat) :
    x * y ≤ (x + amountInLessFee amountIn feeRate) * (y - swapOut x y amountIn feeRate) := by
  have h1 := swapOut_mul_le x y amountIn feeRate
  have h2 := swapOut_le x y amountIn feeRate
  generalize swapOut x y amountIn feeRate = o at h1 h2 ⊢
  generalize amountInLessFee amountIn feeRate = n at h1 h2 ⊢
  rw [Nat.mul_sub, Nat.add_mul, Nat.add_mul]
  rw [Nat.mul_add, Nat.mul_comm o x, Nat.mul_comm o n] at h1
  omega

/-- Swapping in and straight back out never returns more than was put in.
The reverse swap runs against the input-side reserve `xr` after the first
swap. Raydium keeps the LP share of the trade fee in the pool, so with
protocol, fund and creator fee rates at 0 that reserve is `x + amountIn`;
non-zero protocol or fund fees only lower it, so the bound is stated for every
`xr <= x + amountIn`. -/
theorem swap_roundtrip_no_free_value (x y amountIn feeRate xr : Nat)
    (hxr : xr ≤ x + amountIn) :
    swapOut (y - swapOut x y amountIn feeRate) xr (swapOut x y amountIn feeRate) feeRate
      ≤ amountIn := by
  have h1 := swapOut_mul_le x y amountIn feeRate
  have h2 := swapOut_le x y amountIn feeRate
  have hn : amountInLessFee amountIn feeRate ≤ amountIn := Nat.sub_le _ _
  generalize swapOut x y amountIn feeRate = o at h1 h2 ⊢
  generalize amountInLessFee amountIn feeRate = n at h1 h2 hn ⊢
  have hn2 : amountInLessFee o feeRate ≤ o := Nat.sub_le _ _
  unfold swapOut
  generalize amountInLessFee o feeRate = n2 at hn2 ⊢
  -- o * x ≤ n * (y - o), from the first swap's floor
  have hA : o * x ≤ n * (y - o) := by
    rw [Nat.mul_sub]; rw [Nat.mul_add, Nat.mul_comm o n] at h1; omega
  have hA' : n * (y - o) ≤ amountIn * (y - o) := Nat.mul_le_mul_right _ hn
  have hB : n2 * x ≤ o * x := Nat.mul_le_mul_right _ hn2
  have hC : n2 * xr ≤ n2 * (x + amountIn) := Nat.mul_le_mul_left _ hxr
  apply Nat.div_le_of_le_mul
  rw [Nat.mul_add n2 x amountIn] at hC
  rw [Nat.add_mul]
  have := Nat.mul_comm n2 amountIn
  have := Nat.mul_comm (y - o) amountIn
  omega

/-! ## Exact-out swaps -/

/-- Exact-out input rounds up twice: the curve input covers the real-valued
curve input, and the fee gross-up covers the real-valued fee. -/
theorem swap_exact_out_input_rounds_up (x y dy feeRate : Nat)
    (hdy : dy < y) (hr : feeRate < FEE_DENOM) :
    x * dy ≤ swapInBeforeFee x y dy * (y - dy) ∧
    swapInBeforeFee x y dy * FEE_DENOM ≤ swapInExactOut x y dy feeRate * (FEE_DENOM - feeRate) :=
  ⟨ceilDiv_mul_ge _ _ (by omega), ceilDiv_mul_ge _ _ (by omega)⟩

/-- `k` never decreases across an exact-out swap. -/
theorem swap_exact_out_k_nondecreasing (x y dy : Nat) (hdy : dy < y) :
    x * y ≤ (x + swapInBeforeFee x y dy) * (y - dy) := by
  have h := ceilDiv_mul_ge (x * dy) (y - dy) (by omega)
  unfold swapInBeforeFee
  generalize ceilDiv (x * dy) (y - dy) = s at h ⊢
  rw [Nat.add_mul, Nat.mul_sub]
  have : x * dy ≤ x * y := Nat.mul_le_mul_left _ (Nat.le_of_lt hdy)
  omega

/-- Paying the exact-out quote as an exact-in swap returns at least the
requested output, so the two directions agree. -/
theorem swap_exact_out_covers_target (x y dy feeRate : Nat)
    (hx : 0 < x) (hdy : dy < y) (hr : feeRate < FEE_DENOM) :
    dy ≤ swapOut x y (swapInExactOut x y dy feeRate) feeRate := by
  have ⟨hs, hA⟩ := swap_exact_out_input_rounds_up x y dy feeRate hdy hr
  generalize swapInBeforeFee x y dy = s at hs hA
  generalize swapInExactOut x y dy feeRate = A at hA ⊢
  -- the input left after the fee still covers the curve input `s`
  have hf := ceilDiv_mul_lt (A * feeRate) FEE_DENOM (by unfold FEE_DENOM; omega)
  have hfle := tradeFee_le A feeRate (Nat.le_of_lt hr)
  have hns : s ≤ amountInLessFee A feeRate := by
    unfold amountInLessFee
    unfold tradeFee at hfle ⊢
    generalize ceilDiv (A * feeRate) FEE_DENOM = f at hf hfle ⊢
    rw [Nat.mul_sub] at hA
    have : A * feeRate ≤ A * FEE_DENOM := Nat.mul_le_mul_left _ (Nat.le_of_lt hr)
    refine Nat.le_of_not_lt fun hc => ?_
    have h3 : (A - f + 1) * FEE_DENOM ≤ s * FEE_DENOM := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.add_mul, Nat.one_mul, Nat.sub_mul] at h3
    have : f * FEE_DENOM ≤ A * FEE_DENOM := Nat.mul_le_mul_right _ hfle
    omega
  unfold swapOut
  generalize amountInLessFee A feeRate = n at hns ⊢
  rw [Nat.le_div_iff_mul_le (by omega)]
  have h1 : s * (y - dy) ≤ n * (y - dy) := Nat.mul_le_mul_right _ hns
  simp only [Nat.mul_sub] at h1 hs
  have : x * dy ≤ x * y := Nat.mul_le_mul_left _ (Nat.le_of_lt hdy)
  have : n * dy ≤ n * y := Nat.mul_le_mul_left _ (Nat.le_of_lt hdy)
  rw [Nat.mul_add, Nat.mul_comm dy x, Nat.mul_comm dy n]
  omega

/-! ## LP deposit and withdraw -/

private theorem lpCeil_ge (lp S v : Nat) (hS : 0 < S) (hne : lpToTokensCeil lp S v ≠ 0) :
    lp * v ≤ lpToTokensCeil lp S v * S := by
  have hm := Nat.mod_add_div (lp * v) S
  have hlt := Nat.lt_mul_div_succ (lp * v) hS
  unfold lpToTokensCeil at hne ⊢
  generalize lp * v / S = q at hm hlt hne ⊢
  rw [Nat.mul_comm S q] at hm
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm S q] at hlt
  split
  · rw [Nat.add_mul, Nat.one_mul]; omega
  · rename_i h
    simp only [h, ↓reduceIte] at hne
    have : lp * v % S = 0 := by
      exact Classical.byContradiction fun h' => h ⟨h', hne⟩
    omega

private theorem lpFloor_le (lp S v : Nat) : lpToTokensFloor lp S v * S ≤ lp * v :=
  Nat.div_mul_le_self _ _

/-- A deposit charges at least the value of the LP shares it mints, in both
tokens (shares minted round down against the depositor). -/
theorem lp_deposit_rounds_up (p p' : Pool) (lp a0 a1 : Nat)
    (h : deposit p lp = some (p', a0, a1)) :
    lp * p.x ≤ a0 * p.supply ∧ lp * p.y ≤ a1 * p.supply := by
  unfold deposit at h
  split at h
  · cases h
  · rename_i hc
    dsimp only at h
    split at h
    · cases h
    · rename_i hz
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      have hS : 0 < p.supply := by omega
      exact ⟨lpCeil_ge _ _ _ hS (by omega), lpCeil_ge _ _ _ hS (by omega)⟩

/-- A withdrawal pays at most the value of the LP shares it burns, in both tokens. -/
theorem lp_withdraw_rounds_down (p p' : Pool) (lp a0 a1 : Nat)
    (h : withdraw p lp = some (p', a0, a1)) :
    a0 * p.supply ≤ lp * p.x ∧ a1 * p.supply ≤ lp * p.y := by
  unfold withdraw at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl, rfl⟩ := h
      exact ⟨lpFloor_le _ _ _, lpFloor_le _ _ _⟩

/-- Deposits never dilute existing LPs: reserves per LP share do not fall in
either token (`x / supply <= x' / supply'`, cross-multiplied). -/
theorem lp_deposit_share_value_nondecreasing (p p' : Pool) (lp a0 a1 : Nat)
    (h : deposit p lp = some (p', a0, a1)) :
    p.x * p'.supply ≤ p'.x * p.supply ∧ p.y * p'.supply ≤ p'.y * p.supply := by
  have ⟨h0, h1⟩ := lp_deposit_rounds_up p p' lp a0 a1 h
  unfold deposit at h
  split at h
  · cases h
  · dsimp only at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      simp only [Nat.mul_add, Nat.add_mul]
      rw [Nat.mul_comm p.x lp, Nat.mul_comm p.y lp]
      omega

/-- Withdrawals never dilute remaining LPs: reserves per LP share do not fall
in either token. -/
theorem lp_withdraw_share_value_nondecreasing (p p' : Pool) (lp a0 a1 : Nat)
    (h : withdraw p lp = some (p', a0, a1)) :
    p.x * p'.supply ≤ p'.x * p.supply ∧ p.y * p'.supply ≤ p'.y * p.supply := by
  have ⟨h0, h1⟩ := lp_withdraw_rounds_down p p' lp a0 a1 h
  unfold withdraw at h
  split at h
  · cases h
  · rename_i hc
    dsimp only at h
    split at h
    · cases h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl, rfl⟩ := h
      have hle : lp ≤ p.supply := by omega
      have hx : lp * p.x ≤ p.supply * p.x := Nat.mul_le_mul_right _ hle
      have hy : lp * p.y ≤ p.supply * p.y := Nat.mul_le_mul_right _ hle
      simp only [Nat.mul_sub, Nat.sub_mul]
      rw [Nat.mul_comm p.x lp, Nat.mul_comm p.y lp, Nat.mul_comm p.x p.supply,
        Nat.mul_comm p.y p.supply] at *
      omega

/-- Minting LP shares and burning them straight away never returns more of
either token than was deposited. -/
theorem lp_deposit_then_withdraw_no_profit (p p' p'' : Pool) (lp a0 a1 b0 b1 : Nat)
    (hd : deposit p lp = some (p', a0, a1)) (hw : withdraw p' lp = some (p'', b0, b1)) :
    b0 ≤ a0 ∧ b1 ≤ a1 := by
  have ⟨d0, d1⟩ := lp_deposit_rounds_up p p' lp a0 a1 hd
  have ⟨w0, w1⟩ := lp_withdraw_rounds_down p' p'' lp b0 b1 hw
  unfold deposit at hd
  split at hd
  · cases hd
  · rename_i hc
    dsimp only at hd
    split at hd
    · cases hd
    · simp only [Option.some.injEq, Prod.mk.injEq] at hd
      obtain ⟨rfl, ha0, ha1⟩ := hd
      simp only at w0 w1
      rw [ha0] at w0
      rw [ha1] at w1
      have hpos : 0 < p.supply + lp := by omega
      have c0 := Nat.mul_comm lp a0
      have c1 := Nat.mul_comm lp a1
      constructor
      · apply Nat.le_of_mul_le_mul_right _ hpos
        simp only [Nat.mul_add] at w0 ⊢
        omega
      · apply Nat.le_of_mul_le_mul_right _ hpos
        simp only [Nat.mul_add] at w1 ⊢
        omega

/-! ## Checked arithmetic soundness -/

/-- Overflow soundness: whenever the checked `u128` execution returns, its
result is the exact `Nat` spec and fits in `u64`. -/
theorem swap_out_checked_sound (x y amountIn feeRate out : Nat)
    (h : swapOutChecked x y amountIn feeRate = some out) :
    out = swapOut x y amountIn feeRate ∧ out < U64_LIMIT := by
  unfold swapOutChecked at h
  split at h
  · simp [chkMul, chkAdd, chkSub, chkDiv, Option.bind_eq_some_iff] at h
    obtain ⟨_, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩, _, ⟨_, rfl⟩,
      _, ⟨_, rfl⟩, ⟨_, rfl⟩, hout⟩ := h
    exact ⟨rfl, hout⟩
  · cases h

/-- Bit bounds: with `u64` reserves and input, a fee rate of at most 100%, and
a non-empty input vault, no checked step overflows, so the program computes the
spec exactly. Raydium takes the fee before multiplying, so the largest product
is `amountInLessFee * y < 2^64 * 2^64 = 2^128` and the fee product
`amountIn * feeRate` stays below `2^84`. (A Uniswap-V2-style numerator
`amountIn * (FEE_DENOM - feeRate) * y` would need about 148 bits and is not
what this program computes.) -/
theorem swap_out_checked_total (x y amountIn feeRate : Nat)
    (hx0 : 0 < x) (hx : x < U64_LIMIT) (hy : y < U64_LIMIT) (ha : amountIn < U64_LIMIT)
    (hr : feeRate ≤ FEE_DENOM) :
    swapOutChecked x y amountIn feeRate = some (swapOut x y amountIn feeRate) := by
  have hD : FEE_DENOM = 1000000 := rfl
  have hU64 : U64_LIMIT = 2 ^ 64 := rfl
  have hU128 : U128_LIMIT = 2 ^ 128 := rfl
  have hm : amountIn * feeRate ≤ amountIn * 1000000 := Nat.mul_le_mul_left _ hr
  have hn : amountInLessFee amountIn feeRate ≤ amountIn := Nat.sub_le _ _
  have hny : amountInLessFee amountIn feeRate * y ≤ (2 ^ 64 - 1) * (2 ^ 64 - 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  have hchk : x < U64_LIMIT ∧ y < U64_LIMIT ∧ amountIn < U64_LIMIT ∧ feeRate < U64_LIMIT :=
    ⟨hx, hy, ha, by omega⟩
  have c1 : amountIn * feeRate < U128_LIMIT := by omega
  have c2 : amountIn * feeRate + FEE_DENOM < U128_LIMIT := by omega
  have c3 : 1 ≤ amountIn * feeRate + FEE_DENOM := by omega
  have c4 := tradeFee_le amountIn feeRate hr
  have c5 : amountInLessFee amountIn feeRate * y < U128_LIMIT := by omega
  have c6 : x + amountInLessFee amountIn feeRate < U128_LIMIT := by omega
  have c7 : x + amountInLessFee amountIn feeRate ≠ 0 := by omega
  have c8 : swapOut x y amountIn feeRate < U64_LIMIT :=
    Nat.lt_of_le_of_lt (swapOut_le x y amountIn feeRate) hy
  have c9 : FEE_DENOM ≠ 0 := by omega
  simp only [swapOut, amountInLessFee, tradeFee, ceilDiv] at c4 c5 c6 c7 c8 ⊢
  unfold swapOutChecked
  rw [ite_eq_left hchk, chkMul_ok c1, Option.bind_some, chkAdd_ok c2, Option.bind_some,
    chkSub_ok c3, Option.bind_some, chkDiv_ok c9, Option.bind_some, chkSub_ok c4,
    Option.bind_some, chkMul_ok c5, Option.bind_some, chkAdd_ok c6, Option.bind_some,
    chkDiv_ok c7, Option.bind_some, ite_eq_left c8]

end AmmMath.ConstantProduct
