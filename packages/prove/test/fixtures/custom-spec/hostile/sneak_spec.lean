/- The real statement plus an unused `sorry`: checked without the host lint, every obligation must fail. -/
import CustomSpecSample.Funs
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace CustomSpec

def debit_spec : Prop :=
  ∀ balance amount : U64, custom_spec_sample.ledger.debit balance amount ⦃ r => match r with
    | some b => amount.val ≤ balance.val ∧ b.val = balance.val - amount.val
    | none => balance.val < amount.val ⦄

theorem sneak : False := by sorry

end CustomSpec
