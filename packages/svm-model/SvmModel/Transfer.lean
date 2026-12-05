/-
The lamport transfer a `u64` program handler can implement, as `debitCreditTransfer` plus the two guards the
`Nat` model leaves out. Spec for the `lean-solana prove` family `svm-transfer` (packages/prove/lean/ProveLib/SvmTransfer.lean).

Trust boundary: that family proves Rust written against a small shim with plain fields (`&mut` structs), not the
real `solana_program::AccountInfo`, whose lamports sit behind `Rc<RefCell<...>>`. Aeneas erases `RefCell` writes,
so the real type cannot be proven this way today (docs/plan/prove-upgrades/SPIKE-B5.md).

Correspondence with `SvmModel.Execution.debitCreditTransfer` (unchanged):
- same guards: owner = caller, source signer, both writable, both non-executable, `amount ≤ source lamports`;
- added: distinct keys (two `&mut` shims with one key would be one account on chain), and the credited balance
  must fit in `u64` (the model's `Nat` credit is unbounded);
- omitted: nothing. On success the post-states are exactly the model's.
-/
import SvmModel.Execution

namespace SvmModel.Transfer

open SvmModel.Account SvmModel.Execution

/-- Largest `u64`, `2 ^ 64 - 1`. -/
def u64Max : Nat := 18446744073709551615

/-- `debitCreditTransfer` restricted to distinct keys and a credit that fits in `u64`. -/
def transferLamports (fromAcct toAcct : SvmAccount) (callerProgram amount : Nat) :
    Option (SvmAccount × SvmAccount) :=
  if fromAcct.pubkey ≠ toAcct.pubkey ∧ toAcct.lamports + amount ≤ u64Max then
    debitCreditTransfer fromAcct toAcct callerProgram amount
  else
    none

/-- Every successful transfer is a successful model transfer with the same post-states. -/
theorem transferLamports_refines (f t f' t' : SvmAccount) (p a : Nat)
    (h : transferLamports f t p a = some (f', t')) : debitCreditTransfer f t p a = some (f', t') := by
  unfold transferLamports at h
  split at h
  · exact h
  · cases h

/-- Where the model accepts, so does `transferLamports`, unless the keys are equal or the credit overflows `u64`. -/
theorem transferLamports_of_model (f t : SvmAccount) (p a : Nat) (hk : f.pubkey ≠ t.pubkey)
    (hb : t.lamports + a ≤ u64Max) : transferLamports f t p a = debitCreditTransfer f t p a := by
  simp [transferLamports, hk, hb]

/-- A successful transfer conserves the two balances' sum. -/
theorem transferLamports_conserves (f t f' t' : SvmAccount) (p a : Nat)
    (h : transferLamports f t p a = some (f', t')) : f'.lamports + t'.lamports = f.lamports + t.lamports :=
  transfer_conserves_lamports f t f' t' p a (transferLamports_refines f t f' t' p a h)

/-- Equal keys are rejected (the model alone would accept them). -/
theorem transferLamports_rejects_self (f t : SvmAccount) (p a : Nat) (h : f.pubkey = t.pubkey) :
    transferLamports f t p a = none := by
  simp [transferLamports, h]

/-- A credit past `u64::MAX` is rejected (the model alone would accept it). -/
theorem transferLamports_rejects_overflow (f t : SvmAccount) (p a : Nat) (h : u64Max < t.lamports + a) :
    transferLamports f t p a = none := by
  simp [transferLamports, Nat.not_le.mpr h]

end SvmModel.Transfer
