/- Author spec for `escrow::claim` (`--spec author.claim=escrow::claim`).
Change the names to your crate's: `ClaimExample.Funs` is the module Aeneas makes from the package
name `claim_example`, and `claim_example.escrow.claim` is the Rust path with the crate name in front. -/
import ClaimExample.Funs
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace CustomSpec

/-- `claim e signer` never panics. It succeeds exactly when the escrow is unclaimed and the signer
is the recipient; then it pays out the whole held amount and leaves the escrow empty and claimed,
so a second claim fails. Otherwise it returns an error. -/
def claim_spec : Prop :=
  ∀ (e : claim_example.escrow.Escrow) signer,
    claim_example.escrow.claim e signer ⦃ r => match r with
      | .Ok c =>
          e.claimed = false ∧ signer = e.recipient ∧
          c.paid = e.amount ∧
          c.escrow.recipient = e.recipient ∧ c.escrow.amount.val = 0 ∧ c.escrow.claimed = true
      | .Err _ => e.claimed = true ∨ signer ≠ e.recipient ⦄

end CustomSpec
