-- Deliberate exploit mutation: skip_signer_check
-- Bug: Drops the `signer == v.authority` check in `withdraw`, letting any wallet drain an unlocked vault.
-- Only difference from VaultSpecs/TokenVault.lean, one line:
--   was: if !v.locked && signer == v.authority && amount <= v.balance then
--   now: if !v.locked && amount <= v.balance then
-- Expected result: Lean 4 REJECTS `VaultSpecs.TokenVault.withdraw_requires_authority`.
-- END MUTATION HEADER
namespace VaultSpecs.TokenVault

/-- Solana public key modeled as a natural-number identifier. -/
abbrev Pubkey := Nat

/-- On-chain state of a guarded SPL token / SOL vault PDA. -/
structure VaultState where
  authority : Pubkey
  balance : Nat
  locked : Bool
  deriving Repr, DecidableEq

/-- Output of a successful withdrawal instruction. -/
structure WithdrawResult where
  vault : VaultState
  paid : Nat
  deriving Repr, DecidableEq

/-- Permissionless deposit that credits the vault balance without altering authority or lock state. -/
def deposit (v : VaultState) (amount : Nat) : VaultState :=
  { v with balance := v.balance + amount }

/-- Authority-gated withdrawal that refuses locked vaults, wrong signers, and overdrafts. -/
def withdraw (v : VaultState) (signer : Pubkey) (amount : Nat) : Option WithdrawResult :=
  if !v.locked && amount <= v.balance then
    some { vault := { v with balance := v.balance - amount }, paid := amount }
  else
    none

/-- Emergency freeze callable only by the vault authority. -/
def lock (v : VaultState) (signer : Pubkey) : Option VaultState :=
  if signer == v.authority then
    some { v with locked := true }
  else
    none

/-- Every successful withdrawal must have been signed by the vault authority. -/
theorem withdraw_requires_authority
    (v : VaultState) (signer : Pubkey) (amount : Nat) (res : WithdrawResult)
    (h : withdraw v signer amount = some res) :
    signer = v.authority := by
  unfold withdraw at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    exact hcond.1.2
  · cases h

/-- A successful withdrawal conserves total lamports between the vault and the payout. -/
theorem withdraw_conserves_total
    (v : VaultState) (signer : Pubkey) (amount : Nat) (res : WithdrawResult)
    (h : withdraw v signer amount = some res) :
    res.vault.balance + res.paid = v.balance := by
  unfold withdraw at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    injection h with hres
    rw [← hres]
    dsimp
    omega
  · cases h

/-- Depositing funds never mutates the vault authority. -/
theorem deposit_preserves_authority
    (v : VaultState) (amount : Nat) :
    (deposit v amount).authority = v.authority := by
  rfl

/-- A locked vault rejects every withdrawal attempt, even from the authority. -/
theorem locked_vault_blocks_withdraw
    (v : VaultState) (signer : Pubkey) (amount : Nat)
    (hlocked : v.locked = true) :
    withdraw v signer amount = none := by
  unfold withdraw
  simp [hlocked]

/-- A successful withdrawal never pays out more than the vault balance and never inflates balance. -/
theorem withdraw_never_overdraws
    (v : VaultState) (signer : Pubkey) (amount : Nat) (res : WithdrawResult)
    (h : withdraw v signer amount = some res) :
    res.paid ≤ v.balance ∧ res.vault.balance ≤ v.balance := by
  unfold withdraw at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', beq_iff_eq, decide_eq_true_eq] at hcond
    injection h with hres
    rw [← hres]
    dsimp
    omega
  · cases h

/-- Depositing and immediately withdrawing the same amount restores the exact prior vault state. -/
theorem deposit_then_withdraw_roundtrip
    (v : VaultState) (amount : Nat)
    (hopen : v.locked = false) :
    withdraw (deposit v amount) v.authority amount = some { vault := v, paid := amount } := by
  cases v with
  | mk authority balance locked =>
    dsimp at hopen
    subst hopen
    unfold withdraw deposit
    have hle : amount ≤ balance + amount := Nat.le_add_left amount balance
    simp [hle]

end VaultSpecs.TokenVault
