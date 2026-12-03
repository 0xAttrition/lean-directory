-- Deliberate exploit mutation: skip_signer_check
-- Bug: TokenVault.withdraw omits the `signer == v.authority` check, letting any caller drain the vault.
-- Expected result: Lean 4 kernel REJECTS `withdraw_requires_authority`.

namespace VaultSpecs.Mutations.SkipSignerCheck

abbrev Pubkey := Nat

structure VaultState where
  authority : Pubkey
  balance : Nat
  locked : Bool
  deriving Repr, DecidableEq

structure WithdrawResult where
  vault : VaultState
  paid : Nat
  deriving Repr, DecidableEq

-- MUTATED: missing `signer == v.authority` guard
set_option linter.unusedVariables false in
def withdraw (v : VaultState) (signer : Pubkey) (amount : Nat) : Option WithdrawResult :=
  if !v.locked && amount <= v.balance then
    some { vault := { v with balance := v.balance - amount }, paid := amount }
  else
    none

theorem withdraw_requires_authority
    (v : VaultState) (signer : Pubkey) (amount : Nat) (res : WithdrawResult)
    (h : withdraw v signer amount = some res) :
    signer = v.authority := by
  unfold withdraw at h
  split at h
  · rename_i hcond
    simp only [Bool.and_eq_true, Bool.not_eq_true', decide_eq_true_eq] at hcond
    omega
  · cases h

end VaultSpecs.Mutations.SkipSignerCheck
