import CustomSpec
import ProveLib.Common
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace UserProofs
theorem ledger_debit_refines : CustomSpec.debit_spec := by
  unfold CustomSpec.debit_spec
  prove_refines [custom_spec_sample.ledger.debit] [CustomSpec.debit_spec]
end UserProofs
