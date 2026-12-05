/- Author spec module for the Audit.lean checks: one spec per mention-check case. -/
import Crate

namespace CustomSpec

/-- The real statement. -/
def debit_spec : Prop := ∀ b a, my_crate.ledger.debit b a = if a ≤ b then some (b - a) else none

/-- Mentions the function only through a helper definition. -/
def debitOk (b a : Nat) : Prop := my_crate.ledger.debit b a ≠ none ↔ a ≤ b
def wrapped_spec : Prop := ∀ b a, debitOk b a

/-- Never mentions the function. -/
def vacuous_spec : Prop := True

/-- Mentions another crate function only. -/
def other_spec : Prop := ∀ x, my_crate.ledger.other x = x

/-- Tautology: passes the mention check, so the receipt only says what the file states. -/
def taut_spec : Prop := ∀ b a, my_crate.ledger.debit b a = my_crate.ledger.debit b a

/-- Impossible precondition: passes the mention check too. -/
def impossible_spec : Prop := ∀ b a, b < 0 → my_crate.ledger.debit b a = some 7

end CustomSpec
