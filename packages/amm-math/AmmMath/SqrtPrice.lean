/-!
# AmmMath.SqrtPrice

Concentrated-liquidity token amounts for a liquidity `L` between two Q64.64
square-root prices, pinned to Raydium CLMM at commit
`6d7a0f82d2f293c553c69aaf943377367c6c4cc6` (2026-10-27):

* `programs/amm/src/libraries/liquidity_math.rs`
  (`get_delta_amount_0_unsigned`, `get_delta_amount_1_unsigned`)
* `programs/amm/src/libraries/full_math.rs` (`mul_div_floor`, `mul_div_ceil`)

https://github.com/raydium-io/raydium-clmm/tree/6d7a0f82d2f293c553c69aaf943377367c6c4cc6

`full_math.rs` multiplies in 512 bits when 256 would overflow, so `mul_div`
is the exact floor or ceiling whenever the result fits in 256 bits. The only
failures left are a zero lower price (`ZeroSqrtPrice`) and a result above
`u64::MAX` (`MaxTokenOverflow`).
-/

namespace AmmMath.SqrtPrice

def Q64 : Nat := 2 ^ 64
def U64_LIMIT : Nat := 2 ^ 64
def U128_LIMIT : Nat := 2 ^ 128
def U256_LIMIT : Nat := 2 ^ 256

/-- `mul_div_floor`: `floor(a * b / d)`. -/
def mulDivFloor (a b d : Nat) : Nat := a * b / d
/-- `mul_div_ceil`: `(a * b + d - 1) / d`. -/
def mulDivCeil (a b d : Nat) : Nat := (a * b + d - 1) / d
/-- `mul_div_ceil` when `roundUp`, else `mul_div_floor`. -/
def mulDivR (a b d : Nat) (roundUp : Bool) : Nat :=
  if roundUp then mulDivCeil a b d else mulDivFloor a b d

/-- `get_delta_amount_0_unsigned` before the `u64` cap:
`L * 2^64 * (hi - lo) / (lo * hi)`, prices sorted first as the source does. -/
def amount0Delta (L pa pb : Nat) (roundUp : Bool) : Nat :=
  mulDivR (L * Q64) (max pa pb - min pa pb) (min pa pb * max pa pb) roundUp

/-- `get_delta_amount_1_unsigned` before the `u64` cap: `L * (hi - lo) / 2^64`. -/
def amount1Delta (L pa pb : Nat) (roundUp : Bool) : Nat :=
  mulDivR L (max pa pb - min pa pb) Q64 roundUp

/-! ## Checked execution as the program runs it -/

/-- `U256::checked_mul`. -/
def chkMul256 (a b : Nat) : Option Nat := if a * b < U256_LIMIT then some (a * b) else none

/-- `U256::mul_div_{floor,ceil}`: `none` on a zero denominator or a result
that does not fit in 256 bits. -/
def mulDiv256 (a b d : Nat) (roundUp : Bool) : Option Nat :=
  if d = 0 then none
  else if mulDivR a b d roundUp < U256_LIMIT then some (mulDivR a b d roundUp) else none

/-- `get_delta_amount_0_unsigned` with `u128` arguments, the zero-price check,
the checked `U256` product, `mul_div` and the `u64` cap. -/
def amount0DeltaChecked (L pa pb : Nat) (roundUp : Bool) : Option Nat :=
  if L < U128_LIMIT ∧ pa < U128_LIMIT ∧ pb < U128_LIMIT ∧ 0 < min pa pb then
    (chkMul256 (min pa pb) (max pa pb)).bind fun den =>
    (mulDiv256 (L * Q64) (max pa pb - min pa pb) den roundUp).bind fun r =>
    if r < U64_LIMIT then some r else none
  else none

/-- `get_delta_amount_1_unsigned` with `u128` arguments, `mul_div` and the `u64` cap. -/
def amount1DeltaChecked (L pa pb : Nat) (roundUp : Bool) : Option Nat :=
  if L < U128_LIMIT ∧ pa < U128_LIMIT ∧ pb < U128_LIMIT then
    (mulDiv256 L (max pa pb - min pa pb) Q64 roundUp).bind fun r =>
    if r < U64_LIMIT then some r else none
  else none

/-! ## Private helper lemmas -/

private theorem mulDivFloor_le (a b d : Nat) : mulDivFloor a b d ≤ mulDivCeil a b d := by
  unfold mulDivFloor mulDivCeil
  rcases Nat.eq_zero_or_pos d with hd | hd
  · subst hd; simp
  · exact Nat.div_le_div_right (by omega)

/-- The `mul_div` / `u64` tail of both checked functions. -/
private theorem tail_exact (s r : Nat) :
    ((if s < U256_LIMIT then some s else none).bind fun r =>
        if r < U64_LIMIT then some r else none) = some r ↔ r = s ∧ r < U64_LIMIT := by
  by_cases h1 : s < U256_LIMIT
  · by_cases h2 : s < U64_LIMIT
    · simp only [h1, h2, ↓reduceIte, Option.bind_some, Option.some.injEq]
      constructor
      · rintro rfl; exact ⟨rfl, h2⟩
      · rintro ⟨rfl, -⟩; rfl
    · simp only [h1, h2, ↓reduceIte, Option.bind_some]
      constructor
      · intro h; cases h
      · rintro ⟨rfl, h⟩; exact absurd h h2
  · have : ¬ s < U64_LIMIT := by unfold U64_LIMIT; unfold U256_LIMIT at h1; omega
    simp only [h1, ↓reduceIte, Option.bind_none]
    constructor
    · intro h; cases h
    · rintro ⟨rfl, h⟩; exact absurd h this

/-! ## Public theorems -/

/-- Checked `amount_0` is exact: with `u128` arguments the program's checked
`U256` product and `mul_div` never fail spuriously, so the call returns `r`
exactly when the lower price is non-zero, `r` is the `Nat` spec and `r` fits in
`u64`. -/
theorem amount0_delta_checked_exact (L pa pb r : Nat) (roundUp : Bool)
    (hL : L < U128_LIMIT) (ha : pa < U128_LIMIT) (hb : pb < U128_LIMIT) :
    amount0DeltaChecked L pa pb roundUp = some r ↔
      0 < min pa pb ∧ r = amount0Delta L pa pb roundUp ∧ r < U64_LIMIT := by
  have hlo : min pa pb < U128_LIMIT := Nat.lt_of_le_of_lt (Nat.min_le_left _ _) ha
  have hhi : max pa pb < U128_LIMIT := by
    rcases Nat.le_total pa pb with h | h
    · rw [Nat.max_eq_right h]; exact hb
    · rw [Nat.max_eq_left h]; exact ha
  have hden : min pa pb * max pa pb < U256_LIMIT := by
    have := Nat.mul_lt_mul'' hlo hhi
    unfold U128_LIMIT at this; unfold U256_LIMIT; omega
  unfold amount0DeltaChecked
  by_cases hpos : 0 < min pa pb
  · have hmax : 0 < max pa pb := Nat.lt_of_lt_of_le hpos (by
      rcases Nat.le_total pa pb with h | h
      · rw [Nat.min_eq_left h, Nat.max_eq_right h]; exact h
      · rw [Nat.min_eq_right h, Nat.max_eq_left h]; exact h)
    have hd0 : ¬ min pa pb * max pa pb = 0 := Nat.ne_of_gt (Nat.mul_pos hpos hmax)
    simp only [hL, ha, hb, hpos, and_self, ↓reduceIte, chkMul256, hden, Option.bind_some,
      mulDiv256, hd0, true_and]
    exact tail_exact _ _
  · simp [hpos]

/-- Checked `amount_1` is exact in the same sense; it has no zero-price check. -/
theorem amount1_delta_checked_exact (L pa pb r : Nat) (roundUp : Bool)
    (hL : L < U128_LIMIT) (ha : pa < U128_LIMIT) (hb : pb < U128_LIMIT) :
    amount1DeltaChecked L pa pb roundUp = some r ↔
      r = amount1Delta L pa pb roundUp ∧ r < U64_LIMIT := by
  unfold amount1DeltaChecked
  have hQ : ¬ Q64 = 0 := by unfold Q64; omega
  simp only [hL, ha, hb, and_self, ↓reduceIte, mulDiv256, hQ]
  exact tail_exact _ _

/-- Adding liquidity charges the ceiling and removing it pays the floor, so
adding `L` and removing it at once never returns more of either token. -/
theorem add_then_remove_liquidity_no_profit (L pa pb : Nat) :
    amount0Delta L pa pb false ≤ amount0Delta L pa pb true ∧
    amount1Delta L pa pb false ≤ amount1Delta L pa pb true := by
  simp only [amount0Delta, amount1Delta, mulDivR, Bool.false_eq_true, ↓reduceIte]
  exact ⟨mulDivFloor_le _ _ _, mulDivFloor_le _ _ _⟩

/-- Splitting a range at an interior price never pays out more than the
unsplit range, for both tokens (payouts round down). -/
theorem split_range_payout_le_unsplit (L pa pm pb : Nat)
    (hpa : 0 < pa) (ham : pa ≤ pm) (hmb : pm ≤ pb) :
    amount0Delta L pa pm false + amount0Delta L pm pb false ≤ amount0Delta L pa pb false ∧
    amount1Delta L pa pm false + amount1Delta L pm pb false ≤ amount1Delta L pa pb false := by
  simp only [amount0Delta, amount1Delta, mulDivR, Bool.false_eq_true, ↓reduceIte, mulDivFloor,
    Nat.min_eq_left ham, Nat.max_eq_right ham, Nat.min_eq_left hmb, Nat.max_eq_right hmb,
    Nat.min_eq_left (Nat.le_trans ham hmb), Nat.max_eq_right (Nat.le_trans ham hmb)]
  obtain ⟨d1, rfl⟩ := Nat.exists_eq_add_of_le ham
  obtain ⟨d2, rfl⟩ := Nat.exists_eq_add_of_le hmb
  have e1 : pa + d1 - pa = d1 := by omega
  have e2 : pa + d1 + d2 - (pa + d1) = d2 := by omega
  have e3 : pa + d1 + d2 - pa = d1 + d2 := by omega
  rw [e1, e2, e3]
  generalize L * Q64 = K
  constructor
  · have h1 := Nat.div_mul_le_self (K * d1) (pa * (pa + d1))
    have h2 := Nat.div_mul_le_self (K * d2) ((pa + d1) * (pa + d1 + d2))
    generalize K * d1 / (pa * (pa + d1)) = q1 at h1 ⊢
    generalize K * d2 / ((pa + d1) * (pa + d1 + d2)) = q2 at h2 ⊢
    have hm : 0 < pa + d1 := by omega
    apply (Nat.le_div_iff_mul_le (Nat.mul_pos hpa (by omega))).2
    have h1' := Nat.mul_le_mul_right (pa + d1 + d2) h1
    have h2' := Nat.mul_le_mul_right pa h2
    have eL : (q1 + q2) * (pa * (pa + d1 + d2)) * (pa + d1) =
        q1 * (pa * (pa + d1)) * (pa + d1 + d2) + q2 * ((pa + d1) * (pa + d1 + d2)) * pa := by
      grind
    have eR : K * (d1 + d2) * (pa + d1) = K * d1 * (pa + d1 + d2) + K * d2 * pa := by grind
    have key : (q1 + q2) * (pa * (pa + d1 + d2)) * (pa + d1) ≤ K * (d1 + d2) * (pa + d1) := by
      rw [eL, eR]; exact Nat.add_le_add h1' h2'
    exact Nat.le_of_mul_le_mul_right key hm
  · have h1 := Nat.div_mul_le_self (L * d1) Q64
    have h2 := Nat.div_mul_le_self (L * d2) Q64
    apply (Nat.le_div_iff_mul_le (by unfold Q64; omega)).2
    rw [Nat.add_mul, Nat.mul_add]
    omega

end AmmMath.SqrtPrice
