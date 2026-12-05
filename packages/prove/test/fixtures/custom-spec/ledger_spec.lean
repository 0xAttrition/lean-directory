/- Author spec for the custom-spec fixture crate (`--spec author.debit=ledger::debit`). -/
import CustomSpecSample.Funs
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace CustomSpec

/-- `debit balance amount` never panics, returns `some (balance - amount)` when `amount ≤ balance`,
and `none` otherwise. -/
def debit_spec : Prop :=
  ∀ balance amount : U64, custom_spec_sample.ledger.debit balance amount ⦃ r => match r with
    | some b => amount.val ≤ balance.val ∧ b.val = balance.val - amount.val
    | none => balance.val < amount.val ⦄

end CustomSpec
