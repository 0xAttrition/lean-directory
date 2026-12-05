import CustomSpec

namespace ProveBridge
theorem ledger_debit_refines : _root_.CustomSpec.debit_spec := fun _ _ => rfl
theorem wrapped_refines : _root_.CustomSpec.wrapped_spec := by
  intro b a
  unfold CustomSpec.debitOk my_crate.ledger.debit
  split <;> simp_all
theorem vacuous_refines : _root_.CustomSpec.vacuous_spec := trivial
theorem other_refines : _root_.CustomSpec.other_spec := fun _ => rfl
theorem taut_refines : _root_.CustomSpec.taut_spec := fun _ _ => rfl
theorem impossible_refines : _root_.CustomSpec.impossible_spec := fun _ _ h => absurd h (Nat.not_lt_zero _)
end ProveBridge
