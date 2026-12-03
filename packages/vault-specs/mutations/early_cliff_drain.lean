-- Deliberate exploit mutation: early_cliff_drain
-- Bug: TimeLockVault.claim omits the `currentSlot >= v.cliffSlot` guard, allowing claims before the cliff slot.
-- Expected result: Lean 4 kernel REJECTS `no_claim_before_cliff`.

namespace VaultSpecs.Mutations.EarlyCliffDrain

abbrev Pubkey := Nat

structure TimeLockState where
  beneficiary : Pubkey
  authority : Pubkey
  totalAllocation : Nat
  claimed : Nat
  cliffSlot : Nat
  endSlot : Nat
  deriving Repr, DecidableEq

structure ClaimResult where
  vault : TimeLockState
  paid : Nat
  deriving Repr, DecidableEq

def linearVested (v : TimeLockState) (currentSlot : Nat) : Nat :=
  if v.endSlot ≤ currentSlot then
    v.totalAllocation
  else
    (v.totalAllocation * currentSlot) / v.endSlot

-- MUTATED: missing `currentSlot >= v.cliffSlot` guard lets beneficiary drain linearly accrued tokens pre-cliff
def claim (v : TimeLockState) (signer : Pubkey) (currentSlot amount : Nat) : Option ClaimResult :=
  if signer == v.beneficiary && v.claimed + amount <= linearVested v currentSlot then
    some {
      vault := { v with claimed := v.claimed + amount }
      paid := amount
    }
  else
    none

theorem no_claim_before_cliff
    (v : TimeLockState) (signer : Pubkey) (currentSlot amount : Nat)
    (_hbefore : currentSlot < v.cliffSlot) :
    claim v signer currentSlot amount = none := by
  unfold claim
  simp

end VaultSpecs.Mutations.EarlyCliffDrain
