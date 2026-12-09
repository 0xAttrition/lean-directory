-- Deliberate exploit mutation: escrow_double_claim
-- Bug: Omits the `!e.settled` check in `settle`, letting the taker replay settlement against an already-settled escrow account.
-- Only difference from VaultSpecs/Escrow.lean, one line:
--   was: if !e.settled && !e.cancelled && signer == e.taker && e.takerDeposit + payment == e.takerAmount then
--   now: if !e.cancelled && signer == e.taker && e.takerDeposit + payment == e.takerAmount then
-- Expected result: Lean 4 REJECTS `VaultSpecs.Escrow.no_double_settle`.
-- END MUTATION HEADER
namespace VaultSpecs.Escrow

/-- Solana public key modeled as a natural-number identifier. -/
abbrev Pubkey := Nat

/-- On-chain state of a two-party atomic swap escrow account. The maker locks `makerDeposit` and asks
`takerAmount` in return; `takerDeposit` is whatever the taker has already paid in. -/
structure EscrowState where
  maker : Pubkey
  taker : Pubkey
  makerDeposit : Nat
  takerAmount : Nat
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

/-- The designated taker pays `payment` in the same step; settlement goes through only when the taker's
recorded deposit plus `payment` is exactly the agreed `takerAmount`. The maker gets the taker's side,
the taker gets the maker's deposit, and the escrow is left empty. -/
def settle (e : EscrowState) (signer : Pubkey) (payment : Nat) : Option SettleResult :=
  if !e.cancelled && signer == e.taker && e.takerDeposit + payment == e.takerAmount then
    some {
      escrow := { e with makerDeposit := 0, takerDeposit := 0, settled := true }
      toMaker := e.takerDeposit + payment
      toTaker := e.makerDeposit
    }
  else
    none

/-- The maker cancels an unsettled escrow: the maker deposit goes back to the maker and any taker
deposit goes back to the taker, so nothing stays locked. -/
def cancel (e : EscrowState) (signer : Pubkey) : Option CancelResult :=
  if !e.settled && !e.cancelled && signer == e.maker then
    some {
      escrow := { e with makerDeposit := 0, takerDeposit := 0, cancelled := true }
      refundToMaker := e.makerDeposit
      refundToTaker := e.takerDeposit
    }
  else
    none

/-- Settlement needs the taker's signature and exactly the agreed amount: the taker's deposit plus the
payment equals `takerAmount`, the maker receives `takerAmount` and the taker receives the maker deposit. -/
theorem settle_requires_agreed_payment
    (e : EscrowState) (signer : Pubkey) (payment : Nat) (res : SettleResult)
    (h : settle e signer payment = some res) :
    signer = e.taker ∧ e.takerDeposit + payment = e.takerAmount ∧
      res.toMaker = e.takerAmount ∧ res.toTaker = e.makerDeposit := by
  unfold settle at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    injection h with hres
    rw [← hres]
    exact ⟨hcond.1.2, hcond.2, hcond.2, rfl⟩
  · cases h

/-- Settlement conserves value: what the escrow held plus the taker's payment equals what is left in the
escrow plus both payouts. -/
theorem settle_conserves_value
    (e : EscrowState) (signer : Pubkey) (payment : Nat) (res : SettleResult)
    (h : settle e signer payment = some res) :
    res.escrow.makerDeposit + res.escrow.takerDeposit + res.toMaker + res.toTaker =
      e.makerDeposit + e.takerDeposit + payment := by
  unfold settle at h
  split at h
  · injection h with hres
    rw [← hres]
    dsimp
    omega
  · cases h

/-- Cancellation requires the maker signature, refunds the maker deposit to the maker and the taker
deposit to the taker, and leaves no deposit in the escrow. -/
theorem cancel_refunds_both_parties
    (e : EscrowState) (signer : Pubkey) (res : CancelResult)
    (h : cancel e signer = some res) :
    signer = e.maker ∧ res.refundToMaker = e.makerDeposit ∧ res.refundToTaker = e.takerDeposit ∧
      res.escrow.makerDeposit = 0 ∧ res.escrow.takerDeposit = 0 := by
  unfold cancel at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    injection h with hres
    rw [← hres]
    exact ⟨hcond.2, rfl, rfl, rfl, rfl⟩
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
    (e : EscrowState) (s1 s2 : Pubkey) (p1 p2 : Nat) (res : SettleResult)
    (h : settle e s1 p1 = some res) :
    settle res.escrow s2 p2 = none := by
  unfold settle at h
  split at h
  · injection h with hres
    rw [← hres]
    unfold settle
    simp
  · cases h

/-- Once an escrow is cancelled, settlement is permanently blocked. -/
theorem no_settle_after_cancel
    (e : EscrowState) (s1 s2 : Pubkey) (p2 : Nat) (res : CancelResult)
    (h : cancel e s1 = some res) :
    settle res.escrow s2 p2 = none := by
  unfold cancel at h
  split at h
  · injection h with hres
    rw [← hres]
    unfold settle
    simp
  · cases h

/-- Once an escrow settles, cancellation is permanently blocked. -/
theorem no_cancel_after_settle
    (e : EscrowState) (s1 s2 : Pubkey) (p1 : Nat) (res : SettleResult)
    (h : settle e s1 p1 = some res) :
    cancel res.escrow s2 = none := by
  unfold settle at h
  split at h
  · injection h with hres
    rw [← hres]
    unfold cancel
    simp
  · cases h

end VaultSpecs.Escrow
