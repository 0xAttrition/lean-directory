-- Deliberate mutation: fee_not_capped
-- Bug: the transfer fee drops the `min(_, maximum_fee)` cap.
-- Expected result: the Lean kernel REJECTS `transfer_fee_bounded`.
import MintProof.TransferFee

namespace MintProof.Mutations.FeeNotCapped
open MintProof

-- BEGIN MUTATION (the test harness strips this block to build the positive control)
-- MUTATED: no maximum_fee cap
def computeTransferFee (amount : Nat) (fee : TransferFee) : Nat :=
  if fee.transferFeeBps.toNat = 0 ∨ amount = 0 then
    0
  else
    (amount * fee.transferFeeBps.toNat + (maxFeeBasisPoints - 1)) / maxFeeBasisPoints
-- END MUTATION

theorem transfer_fee_bounded (amount : Nat) (fee : TransferFee)
    (hbps : fee.transferFeeBps.toNat ≤ maxFeeBasisPoints) :
    computeTransferFee amount fee ≤ fee.maximumFee.toNat ∧
    computeTransferFee amount fee ≤ amount := by
  unfold computeTransferFee
  split
  · exact ⟨Nat.zero_le _, Nat.zero_le _⟩
  · refine ⟨Nat.min_le_right _ _, Nat.le_trans (Nat.min_le_left _ _) ?_⟩
    have hmul : amount * fee.transferFeeBps.toNat ≤ amount * maxFeeBasisPoints :=
      Nat.mul_le_mul_left amount hbps
    unfold maxFeeBasisPoints at hmul ⊢
    omega

end MintProof.Mutations.FeeNotCapped
