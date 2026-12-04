/- Spec family `fee-split`: `VaultSpecs.FeeSplitter.split`.
Rust shape: a struct with fields `treasury_bps, creator_bps: u16`, `pool, treasury, creator: u64`;
`split(s)` returns the new struct. Any error type. -/
import ProveLib.Common
import VaultSpecs.FeeSplitter
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace ProveLib

/-- Two floor shares whose weights sum to 10,000 bps never exceed the pool. -/
theorem floor_shares_le_pool (p t c : Nat) (h : t + c = 10000) : p * t / 10000 + p * c / 10000 ≤ p := by
  have h1 : 10000 * (p * t / 10000) ≤ p * t := Nat.mul_div_le (p * t) 10000
  have h2 : 10000 * (p * c / 10000) ≤ p * c := Nat.mul_div_le (p * c) 10000
  have hmul : 10000 * (p * t / 10000 + p * c / 10000) ≤ 10000 * p := by
    calc 10000 * (p * t / 10000 + p * c / 10000)
        = 10000 * (p * t / 10000) + 10000 * (p * c / 10000) := Nat.mul_add _ _ _
      _ ≤ p * t + p * c := Nat.add_le_add h1 h2
      _ = p * (t + c) := (Nat.mul_add p t c).symm
      _ = 10000 * p := by rw [h, Nat.mul_comm]
  exact Nat.le_of_mul_le_mul_left hmul (by decide)

end ProveLib

set_option hygiene false in
/-- `split(s)` refines `VaultSpecs.FeeSplitter.split`: never panics, `Ok w` is exactly the spec state, and
`Err` happens only when the spec rejects or a new balance would not fit in `u64`. -/
macro "refines_fee_split" thm:ident f:ident ":=" pf:term : command => `(
theorem $thm :
    ∀ s, $f s ⦃ r => match r with
      | .Ok w => VaultSpecs.FeeSplitter.split
            ⟨s.treasury_bps.val, s.creator_bps.val, s.pool.val, s.treasury.val, s.creator.val⟩ =
          some ⟨w.treasury_bps.val, w.creator_bps.val, w.pool.val, w.treasury.val, w.creator.val⟩
      | .Err _ => ∀ n, VaultSpecs.FeeSplitter.split
            ⟨s.treasury_bps.val, s.creator_bps.val, s.pool.val, s.treasury.val, s.creator.val⟩ = some n →
          U64.max < n.treasury ∨ U64.max < n.creator ⦄ := $pf)

/-- Family script: the generic script plus the two floor-division bounds the arithmetic needs. -/
macro "prove_fee_split" "[" defs:ident,* "]" "[" specs:ident,* "]" : tactic => `(tactic| (
  intro s
  have _hsum := ProveLib.floor_shares_le_pool s.pool.val s.treasury_bps.val s.creator_bps.val
  have _ht := ProveLib.mul_div_le_left s.pool.val s.treasury_bps.val 10000
  have _hc := ProveLib.mul_div_le_left s.pool.val s.creator_bps.val 10000
  prove_refines [$defs,*] [$specs,*]))
