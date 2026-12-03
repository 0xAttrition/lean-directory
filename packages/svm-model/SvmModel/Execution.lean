import SvmModel.Account

namespace SvmModel.Execution

open SvmModel.Account

/--
Debit `amount` lamports from `fromAcct` and credit `amount` lamports to `toAcct`.
Enforces Solana runtime rules:
- `callerProgram` must be the `owner` of `fromAcct`
- `fromAcct` must be a signer, writable, and non-executable
- `toAcct` must be writable and non-executable
- `fromAcct.lamports` must be at least `amount`
-/
def debitCreditTransfer
    (fromAcct toAcct : SvmAccount)
    (callerProgram : Nat)
    (amount : Nat) : Option (SvmAccount × SvmAccount) :=
  if fromAcct.owner == callerProgram &&
     fromAcct.isSigner &&
     fromAcct.isWritable &&
     !fromAcct.executable &&
     toAcct.isWritable &&
     !toAcct.executable &&
     amount <= fromAcct.lamports then
    some ({ fromAcct with lamports := fromAcct.lamports - amount },
          { toAcct with lamports := toAcct.lamports + amount })
  else
    none

/--
Update an account's data length and data hash.
Enforces Solana runtime rules: only the account owner may mutate data, and the
account must be writable and non-executable.
-/
def mutateAccountData
    (acct : SvmAccount)
    (callerProgram : Nat)
    (newDataLen : Nat)
    (newDataHash : Nat) : Option SvmAccount :=
  if acct.owner == callerProgram && acct.isWritable && !acct.executable then
    some { acct with dataLen := newDataLen, dataHash := newDataHash }
  else
    none

/--
Check privilege propagation across a Cross-Program Invocation (CPI).
A callee may inherit or attenuate privileges from the caller, and can never
escalate `isSigner` or `isWritable` beyond the caller's privileges.
-/
def cpiInvoke (callerMeta calleeMeta : AccountMeta) : Option AccountMeta :=
  if callerMeta.pubkey == calleeMeta.pubkey &&
     (!calleeMeta.isSigner || callerMeta.isSigner) &&
     (!calleeMeta.isWritable || callerMeta.isWritable) then
    some calleeMeta
  else
    none

/-- Formal SVM instruction operating on an indexed transaction account list. -/
inductive SvmIx where
  | transfer (callerProgram : Nat) (fromIdx : Nat) (toIdx : Nat) (amount : Nat)
  | mutateData (callerProgram : Nat) (acctIdx : Nat) (newDataLen : Nat) (newDataHash : Nat)
  | cpiCheck (acctIdx : Nat) (calleeMeta : AccountMeta)
  deriving Repr, DecidableEq

/-- Execute one SVM instruction against a transaction's account list. -/
def runIx (accounts : List SvmAccount) (ix : SvmIx) : Option (List SvmAccount) :=
  match ix with
  | SvmIx.transfer callerProgram fromIdx toIdx amount =>
    if fromIdx == toIdx then
      none
    else
      match accounts[fromIdx]?, accounts[toIdx]? with
      | some fromAcct, some toAcct =>
        match debitCreditTransfer fromAcct toAcct callerProgram amount with
        | some (from', to') =>
          some ((accounts.set fromIdx from').set toIdx to')
        | none => none
      | _, _ => none
  | SvmIx.mutateData callerProgram acctIdx newDataLen newDataHash =>
    match accounts[acctIdx]? with
    | some acct =>
      match mutateAccountData acct callerProgram newDataLen newDataHash with
      | some acct' => some (accounts.set acctIdx acct')
      | none => none
    | none => none
  | SvmIx.cpiCheck acctIdx calleeMeta =>
    match accounts[acctIdx]? with
    | some acct =>
      match cpiInvoke (toMeta acct) calleeMeta with
      | some _ => some accounts
      | none => none
    | none => none

/-- Execute a sequential batch of SVM instructions, failing atomically on the first error. -/
def runIxBatch (accounts : List SvmAccount) : List SvmIx → Option (List SvmAccount)
  | [] => some accounts
  | ix :: rest =>
    match runIx accounts ix with
    | none => none
    | some next => runIxBatch next rest

/-- A successful debit/credit transfer conserves the sum of lamports across both accounts. -/
theorem transfer_conserves_lamports
    (fromAcct toAcct from' to' : SvmAccount)
    (callerProgram amount : Nat)
    (h : debitCreditTransfer fromAcct toAcct callerProgram amount = some (from', to')) :
    from'.lamports + to'.lamports = fromAcct.lamports + toAcct.lamports := by
  unfold debitCreditTransfer at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    injection h with hpair
    injection hpair with hfrom hto
    rw [← hfrom, ← hto]
    dsimp
    have hle : amount ≤ fromAcct.lamports := hcond.2
    omega
  · cases h

/-- A successful transfer requires the caller program to own the debited source account. -/
theorem transfer_requires_owner
    (fromAcct toAcct from' to' : SvmAccount)
    (callerProgram amount : Nat)
    (h : debitCreditTransfer fromAcct toAcct callerProgram amount = some (from', to')) :
    callerProgram = fromAcct.owner := by
  unfold debitCreditTransfer at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    exact hcond.1.1.1.1.1.1.symm
  · cases h

/-- A successful transfer requires the debited source account to be a transaction signer. -/
theorem transfer_requires_signer
    (fromAcct toAcct from' to' : SvmAccount)
    (callerProgram amount : Nat)
    (h : debitCreditTransfer fromAcct toAcct callerProgram amount = some (from', to')) :
    fromAcct.isSigner = true := by
  unfold debitCreditTransfer at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    exact hcond.1.1.1.1.1.2
  · cases h

/-- A successful transfer requires both the source and destination accounts to be writable. -/
theorem transfer_requires_writable
    (fromAcct toAcct from' to' : SvmAccount)
    (callerProgram amount : Nat)
    (h : debitCreditTransfer fromAcct toAcct callerProgram amount = some (from', to')) :
    fromAcct.isWritable = true ∧ toAcct.isWritable = true := by
  unfold debitCreditTransfer at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    exact ⟨hcond.1.1.1.1.2, hcond.1.1.2⟩
  · cases h

/-- A transfer requesting more lamports than the source balance is rejected. -/
theorem transfer_rejects_overdraft
    (fromAcct toAcct : SvmAccount)
    (callerProgram amount : Nat)
    (h : amount > fromAcct.lamports) :
    debitCreditTransfer fromAcct toAcct callerProgram amount = none := by
  unfold debitCreditTransfer
  split
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    have hle : amount ≤ fromAcct.lamports := hcond.2
    omega
  · rfl

/-- A transfer involving an executable source or destination account is rejected. -/
theorem transfer_rejects_executable
    (fromAcct toAcct : SvmAccount)
    (callerProgram amount : Nat)
    (h : fromAcct.executable = true ∨ toAcct.executable = true) :
    debitCreditTransfer fromAcct toAcct callerProgram amount = none := by
  unfold debitCreditTransfer
  cases h with
  | inl hf => simp [hf]
  | inr ht => simp [ht]

/-- A program other than the account owner cannot mutate account data. -/
theorem non_owner_cannot_mutate_data
    (acct : SvmAccount)
    (callerProgram newDataLen newDataHash : Nat)
    (h : callerProgram ≠ acct.owner) :
    mutateAccountData acct callerProgram newDataLen newDataHash = none := by
  unfold mutateAccountData
  have hneq : (acct.owner == callerProgram) = false := by
    simp only [beq_eq_false_iff_ne]
    exact fun heq => h heq.symm
  simp [hneq]

/-- A read-only account cannot have its data mutated. -/
theorem readonly_account_immutable
    (acct : SvmAccount)
    (callerProgram newDataLen newDataHash : Nat)
    (h : acct.isWritable = false) :
    mutateAccountData acct callerProgram newDataLen newDataHash = none := by
  unfold mutateAccountData
  simp [h]

/-- An executable account cannot have its data mutated. -/
theorem executable_account_immutable
    (acct : SvmAccount)
    (callerProgram newDataLen newDataHash : Nat)
    (h : acct.executable = true) :
    mutateAccountData acct callerProgram newDataLen newDataHash = none := by
  unfold mutateAccountData
  simp [h]

/-- Mutating account data leaves the account's lamport balance unchanged. -/
theorem mutate_data_preserves_lamports
    (acct acct' : SvmAccount)
    (callerProgram newDataLen newDataHash : Nat)
    (h : mutateAccountData acct callerProgram newDataLen newDataHash = some acct') :
    acct'.lamports = acct.lamports := by
  unfold mutateAccountData at h
  split at h
  · injection h with heq
    rw [← heq]
  · cases h

/-- A CPI call can never grant `isSigner` to a callee when the caller is not a signer. -/
theorem cpi_no_signer_escalation
    (callerMeta calleeMeta granted : AccountMeta)
    (h : cpiInvoke callerMeta calleeMeta = some granted)
    (hs : granted.isSigner = true) :
    callerMeta.isSigner = true := by
  unfold cpiInvoke at h
  split at h
  · rename_i hcond
    injection h with heq
    rw [← heq] at hs
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    cases hcond.1.2 with
    | inl hfalse => rw [hs] at hfalse; cases hfalse
    | inr htrue => exact htrue
  · cases h

/-- A CPI call can never grant `isWritable` to a callee when the caller is read-only. -/
theorem cpi_no_writable_escalation
    (callerMeta calleeMeta granted : AccountMeta)
    (h : cpiInvoke callerMeta calleeMeta = some granted)
    (hw : granted.isWritable = true) :
    callerMeta.isWritable = true := by
  unfold cpiInvoke at h
  split at h
  · rename_i hcond
    injection h with heq
    rw [← heq] at hw
    simp only [Bool.and_eq_true, Bool.or_eq_true, Bool.not_eq_true', beq_iff_eq] at hcond
    cases hcond.2 with
    | inl hfalse => rw [hw] at hfalse; cases hfalse
    | inr htrue => exact htrue
  · cases h

private theorem getElem?_set_ne_helper
    (xs : List SvmAccount) (i j : Nat) (v : SvmAccount) (hne : i ≠ j) :
    (xs.set i v)[j]? = xs[j]? := by
  induction xs generalizing i j with
  | nil => simp
  | cons x rest ih =>
    cases i with
    | zero =>
      cases j with
      | zero => exact absurd rfl hne
      | succ j' => simp
    | succ i' =>
      cases j with
      | zero => simp
      | succ j' =>
        simp only [List.set_cons_succ, List.getElem?_cons_succ]
        exact ih i' j' (fun h => hne (congrArg Nat.succ h))

private theorem totalLamports_set
    (xs : List SvmAccount) (i : Nat) (old new : SvmAccount)
    (h : xs[i]? = some old) :
    totalLamports (xs.set i new) + old.lamports = totalLamports xs + new.lamports := by
  induction xs generalizing i with
  | nil => simp at h
  | cons x rest ih =>
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at h
      subst h
      simp only [List.set_cons_zero, totalLamports]
      omega
    | succ i' =>
      simp only [List.getElem?_cons_succ] at h
      simp only [List.set_cons_succ, totalLamports]
      have hrest := ih i' h
      omega

/-- Every single SVM instruction preserves total lamports across the transaction account list. -/
theorem runIx_conserves_total_lamports
    (accounts : List SvmAccount) (ix : SvmIx) (accounts' : List SvmAccount)
    (h : runIx accounts ix = some accounts') :
    totalLamports accounts' = totalLamports accounts := by
  cases ix with
  | transfer callerProgram fromIdx toIdx amount =>
    unfold runIx at h
    dsimp only at h
    split at h
    · cases h
    · rename_i hne_bool
      have hne : fromIdx ≠ toIdx := by
        intro heq
        apply hne_bool
        simp [heq]
      cases hfrom : accounts[fromIdx]? with
      | none => simp [hfrom] at h
      | some fromAcct =>
        cases hto : accounts[toIdx]? with
        | none => simp [hfrom, hto] at h
        | some toAcct =>
          simp only [hfrom, hto] at h
          cases htx : debitCreditTransfer fromAcct toAcct callerProgram amount with
          | none => simp [htx] at h
          | some pair =>
            simp only [htx] at h
            rcases pair with ⟨from', to'⟩
            dsimp only at h
            injection h with hacc
            rw [← hacc]
            have hcons := transfer_conserves_lamports fromAcct toAcct from' to' callerProgram amount htx
            have hset1 := totalLamports_set accounts fromIdx fromAcct from' hfrom
            have hto_after : (accounts.set fromIdx from')[toIdx]? = some toAcct := by
              rw [getElem?_set_ne_helper accounts fromIdx toIdx from' hne]
              exact hto
            have hset2 := totalLamports_set (accounts.set fromIdx from') toIdx toAcct to' hto_after
            omega
  | mutateData callerProgram acctIdx newDataLen newDataHash =>
    unfold runIx at h
    dsimp only at h
    cases hacct : accounts[acctIdx]? with
    | none => simp [hacct] at h
    | some acct =>
      simp only [hacct] at h
      cases hmut : mutateAccountData acct callerProgram newDataLen newDataHash with
      | none => simp [hmut] at h
      | some acct' =>
        simp only [hmut] at h
        injection h with hacc
        rw [← hacc]
        have hpres := mutate_data_preserves_lamports acct acct' callerProgram newDataLen newDataHash hmut
        have hset := totalLamports_set accounts acctIdx acct acct' hacct
        omega
  | cpiCheck acctIdx calleeMeta =>
    unfold runIx at h
    dsimp only at h
    cases hacct : accounts[acctIdx]? with
    | none => simp [hacct] at h
    | some acct =>
      simp only [hacct] at h
      cases hcpi : cpiInvoke (toMeta acct) calleeMeta with
      | none => simp [hcpi] at h
      | some _ =>
        simp only [hcpi] at h
        injection h with hacc
        rw [← hacc]

/-- Any sequential batch of SVM instructions conserves total lamports across all accounts. -/
theorem batch_conserves_total_lamports
    (ixs : List SvmIx) (accounts accounts' : List SvmAccount)
    (h : runIxBatch accounts ixs = some accounts') :
    totalLamports accounts' = totalLamports accounts := by
  induction ixs generalizing accounts with
  | nil =>
    unfold runIxBatch at h
    injection h with heq
    rw [heq]
  | cons ix rest ih =>
    unfold runIxBatch at h
    cases hstep : runIx accounts ix with
    | none => rw [hstep] at h; cases h
    | some next =>
      rw [hstep] at h
      have h1 := runIx_conserves_total_lamports accounts ix next hstep
      have h2 := ih next h
      omega

end SvmModel.Execution
