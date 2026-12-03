import VaultSpecs.TokenVault

namespace VaultSpecs.Traces

open VaultSpecs.TokenVault

/-- Single instruction in a multi-step TokenVault execution history. -/
inductive VaultAction where
  | deposit (amount : Nat)
  | withdraw (signer : Pubkey) (amount : Nat)
  | lock (signer : Pubkey)
  deriving Repr, DecidableEq

/-- Ghost accounting state pairing the on-chain vault with cumulative deposits and payouts. -/
structure TraceState where
  vault : VaultState
  totalDeposited : Nat
  totalWithdrawn : Nat
  deriving Repr, DecidableEq

/-- Execute one instruction atomically; rejected instructions revert without mutating state. -/
def step (st : TraceState) (act : VaultAction) : TraceState :=
  match act with
  | .deposit amount =>
      { st with
        vault := deposit st.vault amount
        totalDeposited := st.totalDeposited + amount }
  | .withdraw signer amount =>
      match withdraw st.vault signer amount with
      | some res =>
          { st with
            vault := res.vault
            totalWithdrawn := st.totalWithdrawn + res.paid }
      | none => st
  | .lock signer =>
      match lock st.vault signer with
      | some lockedVault => { st with vault := lockedVault }
      | none => st

/-- Fold an arbitrary sequence of vault instructions over an initial trace state. -/
def runTrace (init : TraceState) (actions : List VaultAction) : TraceState :=
  actions.foldl step init

private theorem step_preserves_authority
    (st : TraceState) (act : VaultAction) :
    (step st act).vault.authority = st.vault.authority := by
  cases act with
  | deposit amount =>
      rfl
  | withdraw signer amount =>
      simp only [step]
      cases hw : withdraw st.vault signer amount with
      | none => rfl
      | some res =>
          unfold withdraw at hw
          split at hw
          · injection hw with hres
            rw [← hres]
          · cases hw
  | lock signer =>
      simp only [step]
      cases hl : lock st.vault signer with
      | none => rfl
      | some lockedVault =>
          unfold lock at hl
          split at hl
          · injection hl with hv
            rw [← hv]
          · cases hl

private theorem step_conserves_solvency
    (st : TraceState) (act : VaultAction)
    (hsolv : st.vault.balance + st.totalWithdrawn = st.totalDeposited) :
    (step st act).vault.balance + (step st act).totalWithdrawn = (step st act).totalDeposited := by
  cases act with
  | deposit amount =>
      simp only [step, deposit]
      omega
  | withdraw signer amount =>
      simp only [step]
      cases hw : withdraw st.vault signer amount with
      | none => exact hsolv
      | some res =>
          have hcons := withdraw_conserves_total st.vault signer amount res hw
          dsimp only []
          omega
  | lock signer =>
      simp only [step]
      cases hl : lock st.vault signer with
      | none => exact hsolv
      | some lockedVault =>
          unfold lock at hl
          split at hl
          · injection hl with hv
            rw [← hv]
            exact hsolv
          · cases hl

private theorem step_locked_stays_locked_and_blocks_payout
    (st : TraceState) (act : VaultAction)
    (hlocked : st.vault.locked = true) :
    (step st act).vault.locked = true ∧ (step st act).totalWithdrawn = st.totalWithdrawn := by
  cases act with
  | deposit amount =>
      exact ⟨hlocked, rfl⟩
  | withdraw signer amount =>
      simp only [step, locked_vault_blocks_withdraw st.vault signer amount hlocked, hlocked, and_self]
  | lock signer =>
      simp only [step]
      cases hl : lock st.vault signer with
      | none => exact ⟨hlocked, rfl⟩
      | some lockedVault =>
          unfold lock at hl
          split at hl
          · injection hl with hv
            rw [← hv]
            exact ⟨rfl, rfl⟩
          · cases hl

/-- Across any arbitrary sequence of deposits, withdrawals, and locks, `vault.authority` never changes. -/
theorem vault_trace_preserves_authority
    (init : TraceState) (actions : List VaultAction) :
    (runTrace init actions).vault.authority = init.vault.authority := by
  unfold runTrace
  induction actions generalizing init with
  | nil => rfl
  | cons act rest ih =>
      simp only [List.foldl_cons]
      rw [ih (step init act), step_preserves_authority init act]

/-- Across any arbitrary sequence of instructions, `balance + totalWithdrawn = totalDeposited` is an invariant. -/
theorem vault_trace_conserves_solvency
    (init : TraceState) (actions : List VaultAction)
    (hsolv : init.vault.balance + init.totalWithdrawn = init.totalDeposited) :
    (runTrace init actions).vault.balance + (runTrace init actions).totalWithdrawn =
      (runTrace init actions).totalDeposited := by
  unfold runTrace
  induction actions generalizing init with
  | nil => exact hsolv
  | cons act rest ih =>
      simp only [List.foldl_cons]
      exact ih (step init act) (step_conserves_solvency init act hsolv)

/-- Once a vault is locked, no subsequent trace of any length can unlock it or increase `totalWithdrawn`. -/
theorem vault_trace_lock_is_permanent
    (init : TraceState) (actions : List VaultAction)
    (hlocked : init.vault.locked = true) :
    (runTrace init actions).vault.locked = true ∧
      (runTrace init actions).totalWithdrawn = init.totalWithdrawn := by
  unfold runTrace
  induction actions generalizing init with
  | nil => exact ⟨hlocked, rfl⟩
  | cons act rest ih =>
      simp only [List.foldl_cons]
      have hstep := step_locked_stays_locked_and_blocks_payout init act hlocked
      have hrest := ih (step init act) hstep.1
      exact ⟨hrest.1, hrest.2.trans hstep.2⟩

/-- Cumulative payouts across any valid execution history can never exceed cumulative deposits. -/
theorem vault_trace_total_withdrawn_le_deposited
    (init : TraceState) (actions : List VaultAction)
    (hsolv : init.vault.balance + init.totalWithdrawn = init.totalDeposited) :
    (runTrace init actions).totalWithdrawn ≤ (runTrace init actions).totalDeposited := by
  have hinv := vault_trace_conserves_solvency init actions hsolv
  omega

end VaultSpecs.Traces
