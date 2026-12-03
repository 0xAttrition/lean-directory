# @leansvm/agent-guard

Lean 4 formal verification guardrails, static money-bug scanner, and stdio MCP server for Solana AI agents.

`@leansvm/agent-guard` checks payout splits, basis-point fees, SOL gas reserves, dual-source slippage, monotonic payout leases, pre-sign transaction policies, and ledger reconciliation before an agent signs a Solana transaction. Every theorem in the `AgentGuard` Lean 4 library compiles under `leanprover/lean4:v4.36.0` with zero Mathlib dependencies, zero `sorry`, and zero custom `axiom`. The JavaScript runtime uses pure Node ESM with `BigInt` arithmetic and zero external npm runtime dependencies, running in Node 20+ and Cloudflare Workers.

## Installation & Quick Start

The package is not published to npm yet, so the `npx` and `npm install` forms below work only after publish. From this repo, run the CLI as `node packages/agent-guard/bin/agent-guard.mjs <command>` (the bin name is `leansvm-guard`) and import from `packages/agent-guard/src/index.mjs`. After publish: `npm install @leansvm/agent-guard`.

Build the Lean 4 proof library and run the test suite locally:

```bash
# Compile all 5 Lean 4 modules (35 theorems, 0 sorry, 0 custom axiom)
lake clean && lake build

# Run the 31-test verification suite (Node 20+)
node --test

# Scan a directory or file for Solana money-math and Lean proof bugs
node packages/agent-guard/bin/agent-guard.mjs scan ./src

# Verify Lean files (blocks sorry/axiom) and run lake build
node packages/agent-guard/bin/agent-guard.mjs check
```

## MCP Server Setup (Claude Code, Codex, Cursor)

`leansvm-guard mcp` (locally: `node packages/agent-guard/bin/agent-guard.mjs mcp`) runs a stdio JSON-RPC 2.0 MCP server supporting both newline-delimited JSON-RPC and LSP `Content-Length:` framing.

The configs below use `npx` and work after publish. Before then, set `command` to `node` and `args` to the absolute path of `packages/agent-guard/bin/agent-guard.mjs` followed by `mcp`.

### Claude Code (`.mcp.json` or `~/.claude.json`)

```json
{
  "mcpServers": {
    "leansvm-agent-guard": {
      "command": "npx",
      "args": ["-y", "@leansvm/agent-guard", "mcp"]
    }
  }
}
```

### Codex (`~/.codex/config.toml`)

```toml
[mcp_servers.leansvm-agent-guard]
command = "npx"
args = ["-y", "@leansvm/agent-guard", "mcp"]
```

### Cursor (`.cursor/mcp.json`)

```json
{
  "mcpServers": {
    "leansvm-agent-guard": {
      "command": "npx",
      "args": ["-y", "@leansvm/agent-guard", "mcp"]
    }
  }
}
```

### Exposed MCP Tools

| Tool | Purpose |
| --- | --- |
| `verify_money_math` | Evaluates lamport split conservation, `bps <= 10000` fee bounds, gas reserve floor, dual-source slippage, monotonic lease lock, and optional nonce uniqueness in `BigInt`. Returns a Lean 4 snippet that compiles against `AgentGuard`. |
| `verify_tx_policy` | Checks pre-sign transaction policy: rent-exempt floor (`>= 890880` lamports), single-transaction cap, program allowlist membership, and locked withdrawal destination. Returns a Lean 4 `tx_policy_all_safe` snippet. |
| `scan_code_for_money_bugs` | Statically scans JS, TS, or Lean source text for float lamport math, unchecked `bps`, `Number()`/`parseInt()` casts on u64 amounts, unguarded withdrawals, and Lean `sorry`/`axiom`. |
| `check_slippage_guard` | Runs the integer basis-point dual-source price slippage check (`|quoted - pool| * 10000 <= pool * maxBps`) and rejects `poolPrice = 0`. |
| `list_invariants` | Lists all 35 proven Lean 4 theorems, optionally filtered by category (`money-math`, `slippage`, `lease`, `transaction`, `reconciliation`). |
| `inspect_ai_diff` | Inspects built-in buggy PR demos (`float-lamport-overpay`, `unchecked-bps-overflow`, `gas-reserve-drain`) or scans arbitrary diff text. |

## CLI `scan` Walkthrough

Scan a single file or walk a directory tree (`.js`, `.mjs`, `.cjs`, `.ts`, `.tsx`, `.jsx`, `.lean`; skips `.lake`, `node_modules`, `.git`, `dist`, `build`, `coverage`):

```bash
# Human-readable output (exits 0 on clean, 1 on violations)
npx leansvm-guard scan ./src

# Machine-readable JSON output for CI pipelines
npx leansvm-guard scan ./src --json
```

Example output when bugs are present:

```text
Scanned 1 file(s) in /repo/src
FAIL [HIGH] /repo/src/payouts.ts:2 (no-number-cast-u64 -> AgentGuard.MoneyMath.lamport_split_conserved)
  code: const lamports = Number(rawLamports);
  fix:  Parse u64/lamport strings with `BigInt(...)` instead of `Number()`/`parseInt()`/`parseFloat()` to avoid precision loss above 2^53 - 1.
FAIL [HIGH] /repo/src/payouts.ts:3 (no-float-lamports -> AgentGuard.MoneyMath.lamport_split_conserved)
  code: return Math.round(lamports * (w / total));
  fix:  Use exact BigInt integer arithmetic with floor division `(pool * weight) / totalWeight` and retain `carry = pool - sum(payouts)`.
Found 2 violation(s).
```

### Static Scanner Rules

The scanner strips JS/TS comments, string/template literal text, regex literal bodies, and nested Lean comments while preserving exact 1-based line numbers.

| Rule | Severity | Detects | Backing Theorem |
| --- | --- | --- | --- |
| `no-float-lamports` | `high` | `Math.round`/`Math.floor`/`Math.ceil`/`Math.trunc`, decimal multipliers, pre-divided ratios, or non-BigInt integer division on lamport amounts | `AgentGuard.MoneyMath.lamport_split_conserved` |
| `require-bps-bound` | `high` | Basis-point arithmetic without an explicit `<= 10000` / `> 10000` / `MAX_BPS` bound check | `AgentGuard.MoneyMath.bps_fee_bounded` |
| `no-number-cast-u64` | `high` | `Number(...)`, `parseInt(...)`, or `parseFloat(...)` on u64/lamport/balance/supply fields (precision loss above `2^53 - 1`) | `AgentGuard.MoneyMath.lamport_split_conserved` |
| `require-reserve-floor` | `high` | Balance withdraw, sweep, or `SystemProgram.transfer` without a SOL gas reserve check | `AgentGuard.MoneyMath.reserve_floor_preserved` |
| `no-sorry` | `critical` | `sorry` placeholder in Lean 4 proof code | `Lean4.Kernel.NoSorry` |
| `no-custom-axiom` | `critical` | Custom `axiom` declaration in Lean 4 proof code | `Lean4.Kernel.NoCustomAxiom` |

## Git Pre-Commit Hook Guide

Install `.leansvm-guard.json` and an executable `.git/hooks/pre-commit` hook in one command:

```bash
npx leansvm-guard init --write-hook
```

Before publish, run `node packages/agent-guard/bin/agent-guard.mjs init --write-hook`.

To gate commits on both Lean proof checks and the JS/TS money-bug scanner, place this in `.git/hooks/pre-commit` (`chmod +x .git/hooks/pre-commit`):

```sh
#!/usr/bin/env sh
set -e

npx leansvm-guard check
npx leansvm-guard scan ./src
```

`leansvm-guard check` scans `.lean` files for `sorry` and custom `axiom` declarations, then executes `lake build` when a `lakefile.toml` or `lakefile.lean` exists in the target directory. Pass `--no-lake` to run only the static Lean integrity scan.

## JavaScript API

```js
import {
  INVARIANTS,
  RENT_EXEMPT_MIN_LAMPORTS,
  checkMoneyInvariants,
  verifyTxPolicy,
  scanSourceForMoneyBugs,
  checkSlippageGuard,
} from "@leansvm/agent-guard";

// 1. Verify payout split, fee bps, reserve floor, slippage, and lease lock
const money = checkMoneyInvariants({
  poolLamports: "1000000000",
  weights: [50, 30, 20],
  reserveLamports: "20000000",
  walletBalanceLamports: "1500000000",
  feeBps: 250,
  quotedPrice: 1_000_000,
  poolPrice: 1_002_000,
  maxSlippageBps: 50,
  nowSec: 1_700_000_120,
  leaseUntilSec: 1_700_000_060,
});

// 2. Verify pre-sign transaction policy before signing
const tx = verifyTxPolicy({
  amountLamports: 1_500_000,
  maxTxLamports: 50_000_000,
  rentFloorLamports: RENT_EXEMPT_MIN_LAMPORTS, // 890880n
  programId: "11111111111111111111111111111111",
  allowedPrograms: ["11111111111111111111111111111111"],
  dest: "7xKXtg2CW87d97TXJSDpbD5jBkheTqA83TZRuJosgAsU",
  withdrawTo: "7xKXtg2CW87d97TXJSDpbD5jBkheTqA83TZRuJosgAsU",
});

// 3. Scan agent-generated source code before writing or merging
const scan = scanSourceForMoneyBugs(sourceCode, "src/payouts.ts");
```

## Complete Theorem Index (35 Proven Theorems across 5 Modules)

Every theorem below is verified by the Lean 4 kernel (`lake build`) and mirrored 1:1 in `INVARIANTS`.

### `AgentGuard.MoneyMath` (12 theorems)

| Theorem | Statement |
| --- | --- |
| `floor_share_mul_le` | `totalWeight > 0 -> floorShare pool weight totalWeight * totalWeight <= pool * weight` |
| `floor_share_le_pool` | `totalWeight > 0 -> weight <= totalWeight -> floorShare pool weight totalWeight <= pool` |
| `sum_floor_shares_mul_le` | `totalWeight > 0 -> sumList (floorPayouts pool weights totalWeight) * totalWeight <= pool * sumList weights` |
| `sum_floor_shares_le_pool` | `totalWeight > 0 -> sumList weights <= totalWeight -> sumList (floorPayouts pool weights totalWeight) <= pool` |
| `lamport_split_conserved` | `totalWeight > 0 -> sumList weights <= totalWeight -> sumList (floorPayouts pool weights totalWeight) + carryLamports pool weights totalWeight = pool` |
| `carry_bounded_by_pool` | `carryLamports pool weights totalWeight <= pool` |
| `bps_fee_bounded` | `bps <= 10000 -> bpsFee amount bps <= amount` |
| `bps_fee_plus_net` | `bps <= 10000 -> bpsFee amount bps + bpsNet amount bps = amount` |
| `bps_fee_zero` | `bpsFee amount 0 = 0` |
| `bps_fee_full` | `bpsFee amount 10000 = amount` |
| `reserve_floor_preserved` | `balance >= reserve + amount -> withdrawLamports balance amount >= reserve` |
| `reserve_withdrawal_conserved` | `balance >= reserve + amount -> withdrawLamports balance amount + amount = balance` |

### `AgentGuard.Slippage` (6 theorems)

| Theorem | Statement |
| --- | --- |
| `abs_diff_self` | `absDiff a a = 0` |
| `abs_diff_symm` | `absDiff a b = absDiff b a` |
| `slippage_equal_prices_accepted` | `poolPrice > 0 -> withinSlippage poolPrice poolPrice maxBps` |
| `slippage_guard_sound` | `checkSlippageBps quotedPrice poolPrice maxBps = true <-> withinSlippage quotedPrice poolPrice maxBps` |
| `slippage_guard_rejects_excess` | `absDiff quotedPrice poolPrice * 10000 > poolPrice * maxBps -> checkSlippageBps quotedPrice poolPrice maxBps = false` |
| `slippage_guard_rejects_zero_pool` | `checkSlippageBps quotedPrice 0 maxBps = false` |

### `AgentGuard.Lease` (5 theorems)

| Theorem | Statement |
| --- | --- |
| `lease_lock_monotonic` | `canAcquireLease now oldLeaseUntil -> duration > 0 -> (acquireLease holder now duration).leaseUntil > oldLeaseUntil` |
| `lease_prevents_concurrent_acquire` | `t < (acquireLease holder now duration).leaseUntil -> not (canAcquireLease t (acquireLease holder now duration).leaseUntil)` |
| `lease_reacquirable_after_expiry` | `t >= (acquireLease holder now duration).leaseUntil -> canAcquireLease t (acquireLease holder now duration).leaseUntil` |
| `intent_before_sign_unique` | `not (canSettleIntent (recordIntent ledger nonce) nonce)` |
| `intent_settle_preserves_settled` | `prev in ledger.settledNonces -> not (canSettleIntent (recordIntent ledger nonce) prev)` |

### `AgentGuard.Transaction` (7 theorems)

| Theorem | Statement |
| --- | --- |
| `payout_meets_rent_floor` | `meetsRentFloor amount rentFloor -> amount >= 890880` |
| `tx_cap_enforced` | `txPolicySafe policy intent -> intent.amountLamports <= policy.maxTxLamports` |
| `allowlist_program_permitted` | `txPolicySafe policy intent -> intent.programId in policy.allowedPrograms` |
| `withdraw_destination_locked` | `txPolicySafe policy intent -> intent.dest = policy.withdrawTo` |
| `tx_policy_all_safe` | `checkTxPolicy policy intent = true <-> txPolicySafe policy intent` |
| `tx_policy_rejects_below_rent` | `intent.amountLamports < 890880 -> checkTxPolicy policy intent = false` |
| `tx_policy_rejects_over_cap` | `intent.amountLamports > policy.maxTxLamports -> checkTxPolicy policy intent = false` |

### `AgentGuard.Reconciliation` (5 theorems)

| Theorem | Statement |
| --- | --- |
| `books_balance_exact` | `reserve + paidLines <= claimed -> paidLines + derivedCarry claimed reserve paidLines + reserve = claimed` |
| `payer_own_sol_preserved` | `reserve + paidLines <= claimed -> walletAfterPayouts payerOwn claimed paidLines = payerOwn + reserve + derivedCarry claimed reserve paidLines /\ walletAfterPayouts payerOwn claimed paidLines >= payerOwn + reserve` |
| `zero_paid_keeps_full_carry` | `reserve <= claimed -> derivedCarry claimed reserve 0 = claimed - reserve /\ derivedCarry claimed reserve 0 + reserve = claimed` |
| `incremental_payout_preserves_books` | `reserve + paidLines + delta <= claimed -> derivedCarry claimed reserve (paidLines + delta) + delta = derivedCarry claimed reserve paidLines /\ (paidLines + delta) + derivedCarry claimed reserve (paidLines + delta) + reserve = claimed` |
| `derived_carry_le_distributable` | `derivedCarry claimed reserve paidLines <= claimed - reserve` |

## Security & Trust Scope

### Verified by the Lean 4 Kernel

- Mathematical properties of the pure `Nat` / `String` models in `AgentGuard/*.lean` under Lean 4's core axioms (zero `sorry`, zero custom `axiom`).
- Concrete proof obligations generated by `checkMoneyInvariants` and `verifyTxPolicy` when compiled via `lake env lean`.

### Checked by the JavaScript Runtime & Static Scanner

- Exact `BigInt` arithmetic mirroring the Lean definitions without IEEE-754 precision loss.
- Deterministic line-accurate static pattern checks across JS, TS, and Lean source files (`scanSourceForMoneyBugs` and `leansvm-guard scan`).

### Outside Scope (Caller Responsibilities)

- **RPC and oracle integrity**: `@leansvm/agent-guard` validates the numbers passed to it; the caller must fetch authentic on-chain balances, quotes, and slot state from trusted RPC/oracle sources.
- **Database atomicity**: `AgentGuard.Lease` models atomic compare-and-set lease acquisition and append-only nonce persistence; the caller must back these with atomic SQL/D1 transactions or on-chain PDA state.
- **Key custody and runtime isolation**: Private-key storage, hardware signing, and process isolation stay in the host runtime.
- **Dynamic JS obfuscation**: `scanSourceForMoneyBugs` performs lexical and pattern analysis on source text; keep runtime guards (`checkMoneyInvariants`, `verifyTxPolicy`) in the signing path to catch dynamically constructed values.

## License

MIT
