/- Stand-in for an Aeneas crate module, in plain Lean so the Audit.lean checks run without Mathlib. -/
namespace my_crate

def ledger.debit (balance amount : Nat) : Option Nat :=
  if amount ≤ balance then some (balance - amount) else none

def ledger.other (x : Nat) : Nat := x

end my_crate
