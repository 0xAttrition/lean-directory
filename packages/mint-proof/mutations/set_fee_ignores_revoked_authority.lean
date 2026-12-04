-- Deliberate mutation: set_fee_ignores_revoked_authority
-- Bug: SetTransferFee no longer checks that the fee authority is present (isZeroPubkey guard dropped).
-- Expected result: the Lean kernel REJECTS `fee_authority_revoked_immutable`.
import MintProof.TransferFee

namespace MintProof.Mutations.SetFeeIgnoresRevokedAuthority
open MintProof

-- BEGIN MUTATION (the test harness strips this block to build the positive control)
-- MUTATED: only the bps bound is checked
def applySetTransferFee (cfg : TransferFeeConfig) (currentEpoch : UInt64)
    (newBps : UInt16) (newMaximumFee : UInt64) : TransferFeeConfig :=
  if decide (maxFeeBasisPoints < newBps.toNat) then
    cfg
  else
    let older :=
      if cfg.newerTransferFee.epoch.toNat ≤ currentEpoch.toNat then cfg.newerTransferFee
      else cfg.olderTransferFee
    { cfg with
      olderTransferFee := older
      newerTransferFee :=
        { epoch := satAddTwo currentEpoch, maximumFee := newMaximumFee, transferFeeBps := newBps } }
-- END MUTATION

theorem fee_authority_revoked_immutable (cfg : TransferFeeConfig) (currentEpoch : UInt64)
    (newBps : UInt16) (newMaximumFee : UInt64)
    (h : isZeroPubkey cfg.transferFeeConfigAuthority = true) :
    applySetTransferFee cfg currentEpoch newBps newMaximumFee = cfg := by
  unfold applySetTransferFee
  simp [h]

end MintProof.Mutations.SetFeeIgnoresRevokedAuthority
