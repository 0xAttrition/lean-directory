# @leansvm/vault-specs

Machine-checked Lean 4 specifications, Anchor Rust reference programs, and kernel-rejected exploit mutations for Solana vault primitives.

- **Toolchain**: `leanprover/lean4:v4.36.0` (zero Mathlib dependencies, 0 `sorry`, 0 custom `axiom`)
- **Lean files**: 5 modules, 31 proven theorems
- **Anchor reference contracts**: 4 programs with `// @lean-theorem` traceability annotations verified in CI
- **Exploit mutation suite**: 8 mutated `.lean` files proven to fail `lean` with counterexamples
- **JavaScript runtime**: Pure ESM (`src/index.mjs`) with zero runtime dependencies for Node 20+ and Cloudflare Workers

## Architecture

```mermaid
flowchart LR
    subgraph Lean["Lean 4 Specifications (VaultSpecs/)"]
        TV["VaultSpecs.TokenVault (6)"]
        FS["VaultSpecs.FeeSplitter (6)"]
        ES["VaultSpecs.Escrow (7)"]
        TL["VaultSpecs.TimeLockVault (8)"]
        TR["VaultSpecs.Traces (4)"]
        TV --> TR
    end

    subgraph Anchor["Anchor Reference (anchor/)"]
        ATV["anchor/token_vault.rs"]
        AFS["anchor/fee_splitter.rs"]
        AES["anchor/escrow.rs"]
        ATL["anchor/timelock_vault.rs"]
    end

    subgraph Mutations["Exploit Suite (mutations/)"]
        M1["skip_signer_check.lean"]
        M2["bps_exceeds_10000.lean"]
        M3["leak_rounding_dust.lean"]
        M4["fee_splitter_zero_share.lean"]
        M5["escrow_double_claim.lean"]
        M6["early_cliff_drain.lean"]
        M7["escrow_short_payment.lean"]
        M8["timelock_vest_from_zero.lean"]
    end

    subgraph Tooling["Verification & API"]
        CLI["bin/verify-mutations.mjs"]
        API["src/index.mjs"]
        TST["test/vault-specs.test.mjs"]
    end

    TV <-->|"// @lean-theorem"| ATV
    TR <-->|"// @lean-theorem"| ATV
    FS <-->|"// @lean-theorem"| AFS
    ES <-->|"// @lean-theorem"| AES
    TL <-->|"// @lean-theorem"| ATL

    Lean -->|"lake build (exit 0)"| CLI
    Mutations -->|"lean (exit != 0)"| CLI
    Lean --> API
    Mutations --> API
    Anchor -->|"FQN audit"| TST
    CLI --> TST
```

## Contract-to-Theorem-to-Anchor Traceability (31 Theorems)

Every `// @lean-theorem <FQN>` comment in `anchor/*.rs` is checked by `test/vault-specs.test.mjs` against the public `theorem` declarations in `VaultSpecs/*.lean`.

| Contract / Module | Exact Lean Theorem | Anchor Reference | Proven Property |
| --- | --- | --- | --- |
| `TokenVault` (`VaultSpecs/TokenVault.lean`) | `VaultSpecs.TokenVault.withdraw_requires_authority` | `anchor/token_vault.rs` (`withdraw`) | Every successful withdrawal is signed by `vault.authority`. |
| `TokenVault` | `VaultSpecs.TokenVault.withdraw_conserves_total` | `anchor/token_vault.rs` (`withdraw`) | `res.vault.balance + res.paid = v.balance`. |
| `TokenVault` | `VaultSpecs.TokenVault.deposit_preserves_authority` | `anchor/token_vault.rs` (`deposit`) | Depositing funds leaves `vault.authority` unchanged. |
| `TokenVault` | `VaultSpecs.TokenVault.locked_vault_blocks_withdraw` | `anchor/token_vault.rs` (`withdraw`, `lock`) | A locked vault rejects all withdrawals, including from `authority`. |
| `TokenVault` | `VaultSpecs.TokenVault.withdraw_never_overdraws` | `anchor/token_vault.rs` (`withdraw`) | `res.paid <= v.balance` and `res.vault.balance <= v.balance`. |
| `TokenVault` | `VaultSpecs.TokenVault.deposit_then_withdraw_roundtrip` | `anchor/token_vault.rs` (`deposit`) | Depositing then withdrawing `amount` on an unlocked vault restores the exact prior state. |
| `TokenVaultTraces` (`VaultSpecs/Traces.lean`) | `VaultSpecs.Traces.vault_trace_preserves_authority` | `anchor/token_vault.rs` (`token_vault`) | Induction over arbitrary `List VaultAction`: `vault.authority` never changes. |
| `TokenVaultTraces` | `VaultSpecs.Traces.vault_trace_conserves_solvency` | `anchor/token_vault.rs` (`token_vault`) | Induction over arbitrary traces: `balance + totalWithdrawn = totalDeposited`. |
| `TokenVaultTraces` | `VaultSpecs.Traces.vault_trace_lock_is_permanent` | `anchor/token_vault.rs` (`token_vault`, `lock`) | Once locked, no trace of any length can unlock the vault or increase `totalWithdrawn`. |
| `TokenVaultTraces` | `VaultSpecs.Traces.vault_trace_total_withdrawn_le_deposited` | `anchor/token_vault.rs` (`token_vault`) | Cumulative withdrawals across any valid trace never exceed cumulative deposits. |
| `FeeSplitter` (`VaultSpecs/FeeSplitter.lean`) | `VaultSpecs.FeeSplitter.split_bps_sum_valid` | `anchor/fee_splitter.rs` (`initialize`, `split`) | `split` succeeds only when `treasuryBps + creatorBps = 10000`. |
| `FeeSplitter` | `VaultSpecs.FeeSplitter.split_never_overpays` | `anchor/fee_splitter.rs` (`split`) | Floor payouts `(pool * treasuryBps) / 10000 + (pool * creatorBps) / 10000 <= pool`. |
| `FeeSplitter` | `VaultSpecs.FeeSplitter.split_conserves_lamports` | `anchor/fee_splitter.rs` (`split`) | `next.pool + next.treasury + next.creator = s.pool + s.treasury + s.creator` with remainder dust routed to `treasury`. |
| `FeeSplitter` | `VaultSpecs.FeeSplitter.zero_pool_noop` | `anchor/fee_splitter.rs` (`split`) | Splitting an empty pool with valid basis points returns the same state. |
| `FeeSplitter` | `VaultSpecs.FeeSplitter.split_empties_pool` | `anchor/fee_splitter.rs` (`split`) | A successful split sets `pool = 0` and never reduces `treasury` or `creator`. |
| `FeeSplitter` | `VaultSpecs.FeeSplitter.split_multi_round_conserves_lamports` | `anchor/fee_splitter.rs` (`split`) | Induction over `batches : List Nat`: multi-round splits conserve `pool + treasury + creator + sumIncoming batches`. |
| `Escrow` (`VaultSpecs/Escrow.lean`) | `VaultSpecs.Escrow.settle_requires_agreed_payment` | `anchor/escrow.rs` (`settle`) | Settlement needs the taker's signature and `takerDeposit + payment = takerAmount`; the maker receives `takerAmount` and the taker receives `makerDeposit`. |
| `Escrow` | `VaultSpecs.Escrow.settle_conserves_value` | `anchor/escrow.rs` (`settle`) | Escrow balances plus the taker's `payment` equal the remaining balances plus both payouts. |
| `Escrow` | `VaultSpecs.Escrow.cancel_refunds_both_parties` | `anchor/escrow.rs` (`cancel`) | Cancellation requires the maker signature, refunds `makerDeposit` to `maker` and `takerDeposit` to `taker`, and leaves both deposits at `0`. |
| `Escrow` | `VaultSpecs.Escrow.cancel_conserves_value` | `anchor/escrow.rs` (`cancel`) | Cancellation conserves value across remaining deposits and both refunds. |
| `Escrow` | `VaultSpecs.Escrow.no_double_settle` | `anchor/escrow.rs` (`settle`) | Once settled, every subsequent `settle` call returns `none`. |
| `Escrow` | `VaultSpecs.Escrow.no_settle_after_cancel` | `anchor/escrow.rs` (`settle`, `cancel`) | Once cancelled, every subsequent `settle` call returns `none`. |
| `Escrow` | `VaultSpecs.Escrow.no_cancel_after_settle` | `anchor/escrow.rs` (`settle`, `cancel`) | Once settled, every subsequent `cancel` call returns `none`. |
| `TimeLockVault` (`VaultSpecs/TimeLockVault.lean`) | `VaultSpecs.TimeLockVault.no_claim_before_cliff` | `anchor/timelock_vault.rs` (`claim`) | Every claim with `currentSlot < cliffSlot` returns `none`. |
| `TimeLockVault` | `VaultSpecs.TimeLockVault.vested_bounded_by_total` | `anchor/timelock_vault.rs` (`claim`, `linear_vested`) | `vestedAt v currentSlot <= v.totalAllocation` for all slots. |
| `TimeLockVault` | `VaultSpecs.TimeLockVault.claim_requires_beneficiary` | `anchor/timelock_vault.rs` (`claim`) | Every successful claim is signed by `vault.beneficiary`. |
| `TimeLockVault` | `VaultSpecs.TimeLockVault.claimed_never_exceeds_vested` | `anchor/timelock_vault.rs` (`claim`) | `res.vault.claimed <= vestedAt v currentSlot` and `<= v.totalAllocation`. |
| `TimeLockVault` | `VaultSpecs.TimeLockVault.full_vest_at_end_slot` | `anchor/timelock_vault.rs` (`initialize`, `claim`) | When `startSlot < endSlot`, `cliffSlot <= endSlot` and `endSlot <= currentSlot`, `vestedAt` equals `totalAllocation`. |
| `TimeLockVault` | `VaultSpecs.TimeLockVault.nothing_vests_before_start` | `anchor/timelock_vault.rs` (`claim`, `linear_vested`) | `vestedAt v currentSlot = 0` whenever `currentSlot <= startSlot`. |
| `TimeLockVault` | `VaultSpecs.TimeLockVault.vested_never_ahead_of_schedule` | `anchor/timelock_vault.rs` (`claim`, `linear_vested`) | `vestedAt v currentSlot * (endSlot - startSlot) <= totalAllocation * (currentSlot - startSlot)`: vesting is linear from `startSlot`, never from slot 0. |
| `TimeLockVault` | `VaultSpecs.TimeLockVault.claim_preserves_schedule` | `anchor/timelock_vault.rs` (`claim`) | Claiming leaves `beneficiary`, `authority`, `totalAllocation`, `startSlot`, `cliffSlot`, and `endSlot` unchanged. |

## Exploit Mutation Suite (`mutations/`)

Each file in `mutations/` is its production module from `VaultSpecs/` with one line changed to inject one Solana vulnerability. `bin/verify-mutations.mjs` first compiles the reverted file (the production module) as a positive control, then requires the mutation to fail with every error inside a theorem the mutation names and at least one inside its broken theorem. `node bin/verify-mutations.mjs --write` regenerates the files.

| Mutation ID | File | Broken Theorem | Vulnerability Modeled |
| --- | --- | --- | --- |
| `skip_signer_check` | `mutations/skip_signer_check.lean` | `VaultSpecs.TokenVault.withdraw_requires_authority` | Drops `signer == v.authority` in `withdraw`, letting any signer drain the vault. |
| `bps_exceeds_10000` | `mutations/bps_exceeds_10000.lean` | `VaultSpecs.FeeSplitter.split_bps_sum_valid` | Checks each weight `<= 10000` separately instead of summing to `10000`. |
| `leak_rounding_dust` | `mutations/leak_rounding_dust.lean` | `VaultSpecs.FeeSplitter.split_conserves_lamports` | Drops integer-division remainder `dust`, stranding up to 1 lamport per split. |
| `escrow_double_claim` | `mutations/escrow_double_claim.lean` | `VaultSpecs.Escrow.no_double_settle` | Drops `!e.settled`, letting the taker replay settlement. |
| `early_cliff_drain` | `mutations/early_cliff_drain.lean` | `VaultSpecs.TimeLockVault.no_claim_before_cliff` | Drops `currentSlot >= v.cliffSlot`, allowing pre-cliff claims against linear accrual. |
| `fee_splitter_zero_share` | `mutations/fee_splitter_zero_share.lean` | `VaultSpecs.FeeSplitter.split_conserves_lamports` | Omits `+ creatorShare` from `creator`, zeroing creator payouts. |
| `escrow_short_payment` | `mutations/escrow_short_payment.lean` | `VaultSpecs.Escrow.settle_requires_agreed_payment` | Drops `e.takerDeposit + payment == e.takerAmount`, so the taker takes the maker deposit for a short payment, even 0. |
| `timelock_vest_from_zero` | `mutations/timelock_vest_from_zero.lean` | `VaultSpecs.TimeLockVault.vested_never_ahead_of_schedule` | Vests `totalAllocation * currentSlot / endSlot` from slot 0 instead of `startSlot`, releasing most of the allocation at the cliff at mainnet slot numbers. |

## Running Verification

### 1. Build and check all 31 Lean 4 proofs

```bash
lake clean && lake build
```

### 2. Run the mutation verification CLI

Builds `VaultSpecs` (must exit 0, zero `sorry`, zero custom `axiom`) and runs `lean` against every file in `mutations/` (all 8 must exit non-zero):

```bash
node bin/verify-mutations.mjs
# or
npm run verify:mutations
```

### 3. Run the full test suite

Runs metadata checks, zero-`sorry`/zero-`axiom` scans, full `// @lean-theorem` cross-reference audits across all 4 Anchor contracts, `evaluateVaultConfig` tests, real `lean` rejection tests on all 8 mutations, and the `bin/verify-mutations.mjs` CLI end-to-end:

```bash
node --test
```

## JavaScript API

The package is not published to npm yet. Until it is, import from `packages/vault-specs/src/index.mjs` in this repo.

```js
import {
  THEOREM_COUNT,
  VAULT_SPECS,
  VAULT_MUTATIONS,
  evaluateVaultConfig,
} from "@leansvm/vault-specs";

const clean = evaluateVaultConfig([]);
// clean.verified === true
// clean.theoremCount === 31
// clean.passedCount === 31

const broken = evaluateVaultConfig(["early_cliff_drain", "fee_splitter_zero_share"]);
// broken.verified === false
// broken.failedTheorems includes VaultSpecs.TimeLockVault.no_claim_before_cliff
// and VaultSpecs.FeeSplitter.split_conserves_lamports
```

## Formal Model vs On-Chain Bytecode Scope

The Lean 4 kernel verifies the mathematical state-transition models in `VaultSpecs/*.lean` using unbounded natural numbers (`Nat`) and pure functional transitions.

**What this package proves:**
- Every theorem listed in the traceability table holds for all inputs under the Lean 4 kernel with zero `sorry` and zero custom axioms.
- Multi-step invariants in `VaultSpecs.Traces` and `VaultSpecs.FeeSplitter.split_multi_round_conserves_lamports` hold by structural induction over instruction lists of arbitrary length.
- Removing the guarded checks in `mutations/*.lean` breaks the corresponding proofs in `lean`.
- Every `// @lean-theorem` tag in `anchor/*.rs` resolves to a declared theorem in `VaultSpecs/*.lean`.

**What remains outside the Lean 4 trust boundary:**
- Translation equivalence between `VaultSpecs/*.lean` and the Rust code in `anchor/*.rs` is reviewed by hand through `// @lean-theorem` annotations rather than a certified Lean-to-Rust compiler.
- `rustc`, LLVM, sBPF bytecode generation, and the Solana runtime (BPF loader, CPI dispatch, rent exemption, compute metering, sysvar `Clock` accuracy) are not formally verified here.
- Fixed-width integer overflow (`u64`/`u128`), Anchor account discriminators, PDA seed derivation, owner checks, and account-reallocation rules must still be verified with Anchor integration tests and standard Solana security audits before mainnet deployment.

## License

MIT
