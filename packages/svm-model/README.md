# `@leansvm/svm-model`

Lean 4 model of Solana Virtual Machine (SVM) account ownership, rent exemption and lamport conservation, plus a CPI privilege filter, paired with a zero-dependency JavaScript runtime mirror. It is a simplified model, not the runtime: see [What the model does not capture](#what-the-model-does-not-capture).

- Toolchain: `leanprover/lean4:v4.36.0`
- Dependencies: Lean 4 core only (zero Mathlib, zero `sorry`, zero custom `axiom`)
- Runtime: Node.js ESM (`>= 20`), zero external packages

## SVM Runtime Rules Modeled

| Rule | Transition | Enforcement | Primary Theorems |
| --- | --- | --- | --- |
| Account ownership (lamports) | `debitCreditTransfer` | `callerProgram = fromAcct.owner` | `transfer_requires_owner` |
| Signer check | `debitCreditTransfer` | `fromAcct.isSigner = true` | `transfer_requires_signer` |
| Writability check (transfer) | `debitCreditTransfer` | `fromAcct.isWritable = true` and `toAcct.isWritable = true` | `transfer_requires_writable` |
| No overdraft | `debitCreditTransfer` | `amount <= fromAcct.lamports` | `transfer_rejects_overdraft` |
| Lamport conservation | `debitCreditTransfer`, `runIx`, `runIxBatch` | `totalLamports` (the sum over the account list, one term per list entry) is equal before and after execution. It assumes the entries are distinct accounts; the model does not check that no pubkey appears twice | `transfer_conserves_lamports`, `runIx_conserves_total_lamports`, `batch_conserves_total_lamports` |
| Account ownership (data) | `mutateAccountData` | `callerProgram = acct.owner` | `non_owner_cannot_mutate_data` |
| Read-only immutability | `mutateAccountData` | `acct.isWritable = true` | `readonly_account_immutable` |
| Executable immutability | `debitCreditTransfer`, `mutateAccountData` | `acct.executable = false` | `transfer_rejects_executable`, `executable_account_immutable` |
| u64 lamport transfer (`lean-solana prove` family `svm-transfer`) | `transferLamports` | `debitCreditTransfer` plus `fromAcct.pubkey ≠ toAcct.pubkey` and `toAcct.lamports + amount ≤ u64Max` | `transferLamports_refines`, `transferLamports_conserves`, `transferLamports_rejects_self`, `transferLamports_rejects_overflow` |
| CPI signer filter | `cpiInvoke` | `cpiInvoke` returns the callee meta only when the pubkeys match and the callee is not a signer unless the caller is. The theorem restates that condition | `cpi_no_signer_escalation` |
| CPI writable filter | `cpiInvoke` | Same for `isWritable` | `cpi_no_writable_escalation` |

### What the CPI part is

`cpiInvoke` is a boolean filter on two account metas. `cpi_no_signer_escalation` and `cpi_no_writable_escalation` unfold it and restate its `if`, so they carry no more information than the definition. The instruction `SvmIx.cpiCheck` runs the filter and then returns the account list unchanged (or `none`). No instruction in the model performs a CPI call, passes accounts to a callee or applies the callee's changes, so the theorems say nothing about what a callee can do to accounts.

## Solana Mainnet Rent-Exempt Minimums

Formula: `rentExemptMinimum(dataLen) = (128 + dataLen) * 3480 * 2 = (128 + dataLen) * 6960`.

| Account Type | Data Length (`dataLen`) | Total Billed Bytes (`128 + dataLen`) | Rent-Exempt Minimum (lamports) | Rent-Exempt Minimum (SOL) |
| --- | ---: | ---: | ---: | ---: |
| Empty system account | 0 B | 128 B | `890,880` | `0.00089088` |
| SPL Token Mint | 82 B | 210 B | `1,461,600` | `0.00146160` |
| SPL Token Account | 165 B | 293 B | `2,039,280` | `0.00203928` |

## Theorem Index

All 24 public theorems are proven in Lean 4 core without `sorry` or custom axioms.

| FQN | File | Statement |
| --- | --- | --- |
| `SvmModel.Account.rent_exempt_zero_bytes_exact` | `SvmModel/Account.lean` | `rentExemptMinimum 0 = 890880` |
| `SvmModel.Account.rent_exempt_spl_mint_exact` | `SvmModel/Account.lean` | `rentExemptMinimum 82 = 1461600` |
| `SvmModel.Account.rent_exempt_spl_token_account_exact` | `SvmModel/Account.lean` | `rentExemptMinimum 165 = 2039280` |
| `SvmModel.Account.rent_exempt_monotonic` | `SvmModel/Account.lean` | `a ≤ b → rentExemptMinimum a ≤ rentExemptMinimum b` |
| `SvmModel.Account.rent_exempt_positive` | `SvmModel/Account.lean` | `0 < rentExemptMinimum dataLen` |
| `SvmModel.Execution.transfer_conserves_lamports` | `SvmModel/Execution.lean` | `from'.lamports + to'.lamports = fromAcct.lamports + toAcct.lamports` |
| `SvmModel.Execution.transfer_requires_owner` | `SvmModel/Execution.lean` | `debitCreditTransfer ... = some ... → callerProgram = fromAcct.owner` |
| `SvmModel.Execution.transfer_requires_signer` | `SvmModel/Execution.lean` | `debitCreditTransfer ... = some ... → fromAcct.isSigner = true` |
| `SvmModel.Execution.transfer_requires_writable` | `SvmModel/Execution.lean` | `debitCreditTransfer ... = some ... → fromAcct.isWritable = true ∧ toAcct.isWritable = true` |
| `SvmModel.Execution.transfer_rejects_overdraft` | `SvmModel/Execution.lean` | `amount > fromAcct.lamports → debitCreditTransfer ... = none` |
| `SvmModel.Execution.transfer_rejects_executable` | `SvmModel/Execution.lean` | `fromAcct.executable = true ∨ toAcct.executable = true → debitCreditTransfer ... = none` |
| `SvmModel.Execution.non_owner_cannot_mutate_data` | `SvmModel/Execution.lean` | `callerProgram ≠ acct.owner → mutateAccountData ... = none` |
| `SvmModel.Execution.readonly_account_immutable` | `SvmModel/Execution.lean` | `acct.isWritable = false → mutateAccountData ... = none` |
| `SvmModel.Execution.executable_account_immutable` | `SvmModel/Execution.lean` | `acct.executable = true → mutateAccountData ... = none` |
| `SvmModel.Execution.mutate_data_preserves_lamports` | `SvmModel/Execution.lean` | `mutateAccountData ... = some acct' → acct'.lamports = acct.lamports` |
| `SvmModel.Execution.cpi_no_signer_escalation` | `SvmModel/Execution.lean` | `cpiInvoke caller callee = some granted → granted.isSigner = true → caller.isSigner = true` |
| `SvmModel.Execution.cpi_no_writable_escalation` | `SvmModel/Execution.lean` | `cpiInvoke caller callee = some granted → granted.isWritable = true → caller.isWritable = true` |
| `SvmModel.Execution.runIx_conserves_total_lamports` | `SvmModel/Execution.lean` | `runIx accounts ix = some accounts' → totalLamports accounts' = totalLamports accounts` |
| `SvmModel.Execution.batch_conserves_total_lamports` | `SvmModel/Execution.lean` | `runIxBatch accounts ixs = some accounts' → totalLamports accounts' = totalLamports accounts` |
| `SvmModel.Transfer.transferLamports_refines` | `SvmModel/Transfer.lean` | `transferLamports ... = some r → debitCreditTransfer ... = some r` |
| `SvmModel.Transfer.transferLamports_of_model` | `SvmModel/Transfer.lean` | `fromAcct.pubkey ≠ toAcct.pubkey → toAcct.lamports + amount ≤ u64Max → transferLamports ... = debitCreditTransfer ...` |
| `SvmModel.Transfer.transferLamports_conserves` | `SvmModel/Transfer.lean` | `transferLamports ... = some (from', to') → from'.lamports + to'.lamports = fromAcct.lamports + toAcct.lamports` |
| `SvmModel.Transfer.transferLamports_rejects_self` | `SvmModel/Transfer.lean` | `fromAcct.pubkey = toAcct.pubkey → transferLamports ... = none` |
| `SvmModel.Transfer.transferLamports_rejects_overflow` | `SvmModel/Transfer.lean` | `u64Max < toAcct.lamports + amount → transferLamports ... = none` |

## Usage

### Build Lean 4 Proofs

```bash
lake clean && lake build
```

### Run Tests

```bash
node --test
```

### JavaScript API

The package is not published to npm yet. Until it is, import from `packages/svm-model/src/index.mjs` in this repo.

```js
import {
  SOLANA_ACCOUNT_OVERHEAD_BYTES,
  LAMPORTS_PER_BYTE_YEAR,
  EXEMPTION_THRESHOLD_YEARS,
  rentExemptMinimum,
  simulateTransfer,
  checkCpiPrivilege,
  SVM_THEOREMS,
} from "@leansvm/svm-model";

const mintRent = rentExemptMinimum(82); // 1461600n

const tx = simulateTransfer(
  { pubkey: 1, owner: 11, lamports: 2_000_000n, dataLen: 0n, dataHash: 0n, executable: false, isSigner: true, isWritable: true },
  { pubkey: 2, owner: 22, lamports: 890_880n, dataLen: 0n, dataHash: 0n, executable: false, isSigner: false, isWritable: true },
  11,
  500_000n,
);

const cpi = checkCpiPrivilege(
  { pubkey: 1, isSigner: false, isWritable: true },
  { pubkey: 1, isSigner: true, isWritable: true },
); // { ok: false, code: "SIGNER_ESCALATION", ... }
```

## Model Scope

Included in this package:
- Account state metadata (`pubkey`, `owner`, `lamports`, `dataLen`, `dataHash`, `executable`, `isSigner`, `isWritable`)
- Solana mainnet rent-exempt minimum calculation using exact natural-number arithmetic
- Single-instruction and sequential-batch debit/credit transfers, data mutations, and plain CPI privilege checks

## What the model does not capture

The model is stricter than Solana in places and silent in others. Do not read a theorem as a statement about the runtime.

- Owner debits: `debitCreditTransfer` refuses a debit unless the source is a signer, in addition to the owner check. On Solana a program can debit an account it owns without that account signing.
- PDA signing: there is no `invoke_signed` and no seed derivation, so a PDA signer cannot be expressed. A transfer from a program-derived account is refused for lack of a signature.
- Conservation: `totalLamports` sums list entries. If two entries carry the same pubkey, the sum no longer means "lamports in the system".
- CPI: see above. The filter does not model privilege propagation through a call chain or callee effects.

Out of scope for this model:
- PDA signing via `invoke_signed` seed derivation
- `u64` lamport overflow ceiling (Lean models `lamports` as unbounded `Nat`)
- Account reallocation limits, rent epoch collection, compute-unit metering, and BPF/sBPF bytecode execution
- Transaction fee deduction, priority fees, and duplicate account key deduplication beyond distinct-index transfer enforcement
