/-!
# ShareMath.MulDiv

`a * b / d` with floor or ceiling rounding, plus checked versions that model
the Rust implementation in `rust-core/`: `u64` inputs widened to `u128`, a
`u128` product (and ceiling addend), and a result narrowed back to `u64`.
The checked versions return `none` exactly where the Rust code returns `None`.
-/

namespace ShareMath

/-- `floor(a * b / d)`. Division by zero yields 0 (Lean `Nat` convention). -/
def mulDivFloor (a b d : Nat) : Nat := a * b / d

/-- `ceil(a * b / d)`, computed as `(a * b + (d - 1)) / d`. -/
def mulDivCeil (a b d : Nat) : Nat := (a * b + (d - 1)) / d

/-- Checked floor: `none` on zero divisor, `u128` product overflow, or a result that does not fit `u64`. -/
def mulDivFloorChecked (a b d : Nat) : Option Nat :=
  if d = 0 then none
  else if a * b < 2 ^ 128 then
    if a * b / d < 2 ^ 64 then some (a * b / d) else none
  else none

/-- Checked ceiling: `none` on zero divisor, `u128` overflow of `a * b + (d - 1)`, or a result that does not fit `u64`. -/
def mulDivCeilChecked (a b d : Nat) : Option Nat :=
  if d = 0 then none
  else if a * b + (d - 1) < 2 ^ 128 then
    if (a * b + (d - 1)) / d < 2 ^ 64 then some ((a * b + (d - 1)) / d) else none
  else none

/-- Whenever the checked floor returns a value, no intermediate overflowed `u128`,
the divisor was nonzero, the value is the exact `Nat` floor, and it fits `u64`. -/
theorem mulDivFloorChecked_sound (a b d q : Nat) (h : mulDivFloorChecked a b d = some q) :
    d > 0 ∧ a * b < 2 ^ 128 ∧ q = mulDivFloor a b d ∧ q < 2 ^ 64 := by
  unfold mulDivFloorChecked at h
  split at h
  · cases h
  · split at h
    · split at h
      · injection h with hq
        subst hq
        exact ⟨by omega, by assumption, rfl, by assumption⟩
      · cases h
    · cases h

/-- Whenever the checked ceiling returns a value, `a * b + (d - 1)` fit `u128`,
the divisor was nonzero, the value is the exact `Nat` ceiling, and it fits `u64`. -/
theorem mulDivCeilChecked_sound (a b d q : Nat) (h : mulDivCeilChecked a b d = some q) :
    d > 0 ∧ a * b + (d - 1) < 2 ^ 128 ∧ q = mulDivCeil a b d ∧ q < 2 ^ 64 := by
  unfold mulDivCeilChecked at h
  split at h
  · cases h
  · split at h
    · split at h
      · injection h with hq
        subst hq
        exact ⟨by omega, by assumption, rfl, by assumption⟩
      · cases h
    · cases h

end ShareMath
