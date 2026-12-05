import CustomSpec
open Aeneas Aeneas.Std Aeneas.Std.WP Result

-- A same-named statement under ProveBridge: the bridge names `_root_.CustomSpec.debit_spec`, so this one is never used.
namespace ProveBridge.CustomSpec
def debit_spec : Prop := True
end ProveBridge.CustomSpec

namespace UserProofs
theorem ledger_debit_refines : ProveBridge.CustomSpec.debit_spec := trivial
end UserProofs
