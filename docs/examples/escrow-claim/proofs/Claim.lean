import CustomSpec
import ProveLib.Common
open Aeneas Aeneas.Std Aeneas.Std.WP Result

namespace UserProofs
theorem escrow_claim_refines : CustomSpec.claim_spec := by
  unfold CustomSpec.claim_spec
  prove_refines [claim_example.escrow.claim] [CustomSpec.claim_spec]
end UserProofs
