-- Deliberate exploit mutation: escrow_double_claim
-- Bug: Escrow.settle omits the `!e.settled` guard, allowing the taker to replay settlement.
-- Expected result: Lean 4 kernel REJECTS `no_double_settle`.

namespace VaultSpecs.Mutations.EscrowDoubleClaim

abbrev Pubkey := Nat

structure EscrowState where
  maker : Pubkey
  taker : Pubkey
  makerDeposit : Nat
  takerDeposit : Nat
  settled : Bool
  cancelled : Bool
  deriving Repr, DecidableEq

structure SettleResult where
  escrow : EscrowState
  toMaker : Nat
  toTaker : Nat
  deriving Repr, DecidableEq

-- MUTATED: missing `!e.settled` guard allows repeated settlement calls
def settle (e : EscrowState) (signer : Pubkey) : Option SettleResult :=
  if !e.cancelled && signer == e.taker then
    some {
      escrow := { e with makerDeposit := 0, takerDeposit := 0, settled := true }
      toMaker := e.takerDeposit
      toTaker := e.makerDeposit
    }
  else
    none

theorem no_double_settle
    (e : EscrowState) (s1 s2 : Pubkey) (res : SettleResult)
    (h : settle e s1 = some res) :
    settle res.escrow s2 = none := by
  unfold settle at h
  split at h
  · injection h with hres
    rw [← hres]
    unfold settle
    simp
  · cases h

end VaultSpecs.Mutations.EscrowDoubleClaim
