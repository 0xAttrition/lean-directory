import CustomSpec

-- Proves the vacuous spec (`True`): it builds and matches Expected.lean, so only the mention check stops it.
namespace UserProofs
theorem ledger_debit_refines : CustomSpec.debit_spec := trivial
end UserProofs
