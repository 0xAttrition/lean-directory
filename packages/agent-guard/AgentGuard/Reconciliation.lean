namespace AgentGuard.Reconciliation

/-- Derived carry from a Books-Are-Truth ledger: always computed from claimed revenue, gas reserve, and settled paid lines rather than stored as a mutable counter. -/
def derivedCarry (claimed reserve paidLines : Nat) : Nat :=
  claimed - reserve - paidLines

/-- Payer wallet balance holding the payer's own SOL alongside claimed protocol revenue after disbursing `paidLines`. -/
def walletAfterPayouts (payerOwn claimed paidLines : Nat) : Nat :=
  payerOwn + claimed - paidLines

theorem books_balance_exact (claimed reserve paidLines : Nat)
    (hBound : reserve + paidLines ≤ claimed) :
    paidLines + derivedCarry claimed reserve paidLines + reserve = claimed := by
  unfold derivedCarry
  omega

theorem payer_own_sol_preserved (payerOwn claimed reserve paidLines : Nat)
    (hBound : reserve + paidLines ≤ claimed) :
    walletAfterPayouts payerOwn claimed paidLines =
      payerOwn + reserve + derivedCarry claimed reserve paidLines ∧
    walletAfterPayouts payerOwn claimed paidLines ≥ payerOwn + reserve := by
  unfold walletAfterPayouts derivedCarry
  omega

theorem zero_paid_keeps_full_carry (claimed reserve : Nat)
    (hReserve : reserve ≤ claimed) :
    derivedCarry claimed reserve 0 = claimed - reserve ∧
    derivedCarry claimed reserve 0 + reserve = claimed := by
  unfold derivedCarry
  omega

theorem incremental_payout_preserves_books (claimed reserve paidLines delta : Nat)
    (hBound : reserve + paidLines + delta ≤ claimed) :
    derivedCarry claimed reserve (paidLines + delta) + delta =
      derivedCarry claimed reserve paidLines ∧
    (paidLines + delta) + derivedCarry claimed reserve (paidLines + delta) + reserve = claimed := by
  unfold derivedCarry
  omega

theorem derived_carry_le_distributable (claimed reserve paidLines : Nat) :
    derivedCarry claimed reserve paidLines ≤ claimed - reserve := by
  unfold derivedCarry
  omega

end AgentGuard.Reconciliation
