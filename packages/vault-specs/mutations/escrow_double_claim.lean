-- Deliberate exploit mutation: escrow_double_claim
-- Bug: Omits the `!e.settled` check in `settle`, letting the taker replay settlement against an already-settled escrow account.
-- Only difference from VaultSpecs/Escrow.lean, one line:
--   was: if !e.settled && !e.cancelled && signer == e.taker then
--   now: if !e.cancelled && signer == e.taker then
-- Expected result: Lean 4 REJECTS `VaultSpecs.Escrow.no_double_settle`.
-- END MUTATION HEADER
namespace VaultSpecs.Escrow

/-- Solana public key modeled as a natural-number identifier. -/
abbrev Pubkey := Nat

/-- On-chain state of a two-party atomic swap escrow account. -/
structure EscrowState where
  maker : Pubkey
  taker : Pubkey
  makerDeposit : Nat
  takerDeposit : Nat
  settled : Bool
  cancelled : Bool
  deriving Repr, DecidableEq

/-- Output of an atomic settlement instruction. -/
structure SettleResult where
  escrow : EscrowState
  toMaker : Nat
  toTaker : Nat
  deriving Repr, DecidableEq

/-- Output of a maker cancellation instruction. -/
structure CancelResult where
  escrow : EscrowState
  refundToMaker : Nat
  refundToTaker : Nat
  deriving Repr, DecidableEq

/-- Atomically swaps maker and taker deposits when signed by the designated taker. -/
def settle (e : EscrowState) (signer : Pubkey) : Option SettleResult :=
  if !e.cancelled && signer == e.taker then
    some {
      escrow := { e with makerDeposit := 0, takerDeposit := 0, settled := true }
      toMaker := e.takerDeposit
      toTaker := e.makerDeposit
    }
  else
    none

/-- Cancels an active escrow and refunds the maker deposit exclusively to the maker. -/
def cancel (e : EscrowState) (signer : Pubkey) : Option CancelResult :=
  if !e.settled && !e.cancelled && signer == e.maker then
    some {
      escrow := { e with makerDeposit := 0, cancelled := true }
      refundToMaker := e.makerDeposit
      refundToTaker := 0
    }
  else
    none

/-- Atomic settlement conserves the combined maker and taker deposit value. -/
theorem settle_conserves_value
    (e : EscrowState) (signer : Pubkey) (res : SettleResult)
    (h : settle e signer = some res) :
    res.escrow.makerDeposit + res.escrow.takerDeposit + res.toMaker + res.toTaker =
      e.makerDeposit + e.takerDeposit := by
  unfold settle at h
  split at h
  · injection h with hres
    rw [← hres]
    dsimp
    omega
  · cases h

/-- Cancellation requires the maker signature, returns the full maker deposit to the maker, and pays nothing to the taker. -/
theorem cancel_refunds_maker_only
    (e : EscrowState) (signer : Pubkey) (res : CancelResult)
    (h : cancel e signer = some res) :
    signer = e.maker ∧ res.refundToMaker = e.makerDeposit ∧ res.refundToTaker = 0 := by
  unfold cancel at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    injection h with hres
    rw [← hres]
    exact ⟨hcond.2, rfl, rfl⟩
  · cases h

/-- Cancellation conserves total value across remaining escrow balances and refunds. -/
theorem cancel_conserves_value
    (e : EscrowState) (signer : Pubkey) (res : CancelResult)
    (h : cancel e signer = some res) :
    res.escrow.makerDeposit + res.escrow.takerDeposit + res.refundToMaker + res.refundToTaker =
      e.makerDeposit + e.takerDeposit := by
  unfold cancel at h
  split at h
  · injection h with hres
    rw [← hres]
    dsimp
    omega
  · cases h

/-- Once an escrow settles, no subsequent settle call can ever succeed. -/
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

/-- Once an escrow is cancelled, settlement is permanently blocked. -/
theorem no_settle_after_cancel
    (e : EscrowState) (s1 s2 : Pubkey) (res : CancelResult)
    (h : cancel e s1 = some res) :
    settle res.escrow s2 = none := by
  unfold cancel at h
  split at h
  · injection h with hres
    rw [← hres]
    unfold settle
    simp
  · cases h

/-- Once an escrow settles, cancellation is permanently blocked. -/
theorem no_cancel_after_settle
    (e : EscrowState) (s1 s2 : Pubkey) (res : SettleResult)
    (h : settle e s1 = some res) :
    cancel res.escrow s2 = none := by
  unfold settle at h
  split at h
  · injection h with hres
    rw [← hres]
    unfold cancel
    simp
  · cases h

end VaultSpecs.Escrow
