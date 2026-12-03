namespace AgentGuard.Transaction

/-- Standard Solana 0-byte account rent-exempt minimum in lamports. -/
def rentExemptMinLamports : Nat := 890880

/-- Pre-sign transaction policy for an autonomous Solana agent. -/
structure TxPolicy where
  maxTxLamports : Nat
  rentFloorLamports : Nat
  allowedPrograms : List String
  withdrawTo : String
  deriving Repr, DecidableEq

/-- Candidate outbound Solana transaction evaluated prior to signing. -/
structure TxIntent where
  amountLamports : Nat
  programId : String
  dest : String
  deriving Repr, DecidableEq

/-- Payout satisfies both the configured rent floor and Solana's 890880-lamport rent-exempt minimum. -/
def meetsRentFloor (amount rentFloor : Nat) : Prop :=
  rentFloor ≥ rentExemptMinLamports ∧ amount ≥ rentFloor

/-- Payout stays within the single-transaction lamport cap. -/
def withinTxCap (amount maxTxLamports : Nat) : Prop :=
  amount ≤ maxTxLamports

/-- Target program ID is present in the policy allowlist. -/
def programAllowed (programId : String) (allowlist : List String) : Prop :=
  programId ∈ allowlist

/-- Withdrawal destination matches the locked treasury address. -/
def withdrawDestLocked (dest withdrawTo : String) : Prop :=
  dest = withdrawTo

/-- Combined pre-sign safety predicate across all four transaction guardrails. -/
def txPolicySafe (policy : TxPolicy) (intent : TxIntent) : Prop :=
  meetsRentFloor intent.amountLamports policy.rentFloorLamports ∧
  withinTxCap intent.amountLamports policy.maxTxLamports ∧
  programAllowed intent.programId policy.allowedPrograms ∧
  withdrawDestLocked intent.dest policy.withdrawTo

/-- Executable boolean pre-sign transaction guardrail matching `txPolicySafe`. -/
def checkTxPolicy (policy : TxPolicy) (intent : TxIntent) : Bool :=
  decide (policy.rentFloorLamports ≥ rentExemptMinLamports) &&
  decide (intent.amountLamports ≥ policy.rentFloorLamports) &&
  decide (intent.amountLamports ≤ policy.maxTxLamports) &&
  decide (intent.programId ∈ policy.allowedPrograms) &&
  decide (intent.dest = policy.withdrawTo)

theorem payout_meets_rent_floor (amount rentFloor : Nat)
    (hRent : meetsRentFloor amount rentFloor) :
    amount ≥ 890880 := by
  unfold meetsRentFloor rentExemptMinLamports at hRent
  omega

theorem tx_cap_enforced (policy : TxPolicy) (intent : TxIntent)
    (hSafe : txPolicySafe policy intent) :
    intent.amountLamports ≤ policy.maxTxLamports := by
  exact hSafe.2.1

theorem allowlist_program_permitted (policy : TxPolicy) (intent : TxIntent)
    (hSafe : txPolicySafe policy intent) :
    intent.programId ∈ policy.allowedPrograms := by
  exact hSafe.2.2.1

theorem withdraw_destination_locked (policy : TxPolicy) (intent : TxIntent)
    (hSafe : txPolicySafe policy intent) :
    intent.dest = policy.withdrawTo := by
  exact hSafe.2.2.2

theorem tx_policy_all_safe (policy : TxPolicy) (intent : TxIntent) :
    checkTxPolicy policy intent = true ↔ txPolicySafe policy intent := by
  unfold checkTxPolicy txPolicySafe meetsRentFloor withinTxCap programAllowed withdrawDestLocked
  simp [Bool.and_eq_true, and_assoc]

theorem tx_policy_rejects_below_rent (policy : TxPolicy) (intent : TxIntent)
    (hBelow : intent.amountLamports < 890880) :
    checkTxPolicy policy intent = false := by
  cases h : checkTxPolicy policy intent with
  | false => rfl
  | true =>
      have hSafe := (tx_policy_all_safe policy intent).mp h
      have hGe := payout_meets_rent_floor intent.amountLamports policy.rentFloorLamports hSafe.1
      omega

theorem tx_policy_rejects_over_cap (policy : TxPolicy) (intent : TxIntent)
    (hOver : intent.amountLamports > policy.maxTxLamports) :
    checkTxPolicy policy intent = false := by
  cases h : checkTxPolicy policy intent with
  | false => rfl
  | true =>
      have hSafe := (tx_policy_all_safe policy intent).mp h
      have hLe := tx_cap_enforced policy intent hSafe
      omega

end AgentGuard.Transaction
