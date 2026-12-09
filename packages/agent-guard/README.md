# @leansvm/agent-guard

Lean 4 formal verification guardrails, static money-bug scanner, and stdio MCP server for Solana AI agents.

`@leansvm/agent-guard` checks payout splits, basis-point fees, SOL gas reserves, dual-source slippage, monotonic payout leases, pre-sign transaction policies, serialized transactions (the transaction firewall), and ledger reconciliation before an agent signs a Solana transaction. Every theorem in the `AgentGuard` Lean 4 library compiles under `leanprover/lean4:v4.36.0` with zero Mathlib dependencies, zero `sorry`, and zero custom `axiom`. The JavaScript runtime uses pure Node ESM with `BigInt` arithmetic and zero external npm runtime dependencies, running in Node 20+ and Cloudflare Workers.

## Installation & Quick Start

The package is not published to npm. From a clone of this repository, run the CLI as `node packages/agent-guard/bin/agent-guard.mjs <command>` (the bin name is `leansvm-guard`) and import from `packages/agent-guard/src/index.mjs`.

Build the Lean 4 proof library and run the test suite locally:

```bash
# Compile all 7 Lean 4 modules (46 theorems, 0 sorry, 0 custom axiom)
lake clean && lake build

# Run the test suite (Node 20+)
node --test

# Scan a directory or file for Solana money-math and Lean proof bugs
node packages/agent-guard/bin/agent-guard.mjs scan ./src

# Verify Lean files (blocks sorry/axiom) and run lake build
node packages/agent-guard/bin/agent-guard.mjs check
```

## MCP Server Setup (Claude Code, Codex, Cursor)

`leansvm-guard mcp` (locally: `node packages/agent-guard/bin/agent-guard.mjs mcp`) runs a stdio JSON-RPC 2.0 MCP server supporting both newline-delimited JSON-RPC and LSP `Content-Length:` framing.

The configs below run the CLI from a clone of this repository. Replace `/path/to/lean-directory` with where you cloned it.

### Claude Code (`.mcp.json` or `~/.claude.json`)

```json
{
  "mcpServers": {
    "leansvm-agent-guard": {
      "command": "node",
      "args": ["/path/to/lean-directory/packages/agent-guard/bin/agent-guard.mjs", "mcp"]
    }
  }
}
```

### Codex (`~/.codex/config.toml`)

```toml
[mcp_servers.leansvm-agent-guard]
command = "node"
args = ["/path/to/lean-directory/packages/agent-guard/bin/agent-guard.mjs", "mcp"]
```

### Cursor (`.cursor/mcp.json`)

```json
{
  "mcpServers": {
    "leansvm-agent-guard": {
      "command": "node",
      "args": ["/path/to/lean-directory/packages/agent-guard/bin/agent-guard.mjs", "mcp"]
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
| `list_invariants` | Lists all 46 proven Lean 4 theorems, optionally filtered by category (`money-math`, `slippage`, `lease`, `transaction`, `reconciliation`, `wire-format`, `firewall`). |
| `check_transaction_firewall` | Decodes a serialized legacy or v0 transaction and checks its top-level instructions against the firewall policy (see below). Runs locally with no RPC. |
| `inspect_ai_diff` | Inspects built-in buggy PR demos (`float-lamport-overpay`, `unchecked-bps-overflow`, `gas-reserve-drain`) or scans arbitrary diff text. |

## CLI `scan` Walkthrough

Scan a single file or walk a directory tree (`.js`, `.mjs`, `.cjs`, `.ts`, `.tsx`, `.jsx`, `.lean`; skips `.lake`, `node_modules`, `.git`, `dist`, `build`, `coverage`):

```bash
# Human-readable output (exits 0 on clean, 1 on violations)
node /path/to/lean-directory/packages/agent-guard/bin/agent-guard.mjs scan ./src

# Machine-readable JSON output for CI pipelines
node /path/to/lean-directory/packages/agent-guard/bin/agent-guard.mjs scan ./src --json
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
node /path/to/lean-directory/packages/agent-guard/bin/agent-guard.mjs init --write-hook
```

The package is not published to npm. Run it from a checkout of this repository, as above.

To gate commits on both Lean proof checks and the JS/TS money-bug scanner, place this in `.git/hooks/pre-commit` (`chmod +x .git/hooks/pre-commit`):

```sh
#!/usr/bin/env sh
set -e

node /path/to/lean-directory/packages/agent-guard/bin/agent-guard.mjs check
node /path/to/lean-directory/packages/agent-guard/bin/agent-guard.mjs scan ./src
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

## Transaction Firewall

`leansvm-guard firewall`, the `check_transaction_firewall` MCP tool and `evaluateTxFirewall(request)` decode a serialized Solana transaction before you sign it and check its **top-level** instructions against a policy. The best verdict is `no_top_level_violation` with the summary "No policy violation found in top-level instructions; CPI inner instructions are not inspected." It never says "safe".

Run it locally. Sending an unsigned transaction to a third-party service before signing leaks your intent, and the local library and stdio MCP need no network.

```bash
# exit 0: no violation found in top-level instructions; exit 1: blocked or invalid input
node packages/agent-guard/bin/agent-guard.mjs firewall <base64-tx> \
  --balance 5000000000 --max-outflow 1000000000
node packages/agent-guard/bin/agent-guard.mjs firewall --request request.json --json
```

```json
{
  "transaction": "<base64 | base58 | hex>",
  "encoding": "base64",
  "signer": "<optional; must sign the transaction. Omitted: every signer of the message is protected, and the fee payer is the one checked against the rent floor>",
  "signerBalanceLamports": "5000000000",
  "trackedAccounts": ["<nonce, stake or token accounts, or multisig authorities, whose debits should also count>"],
  "addressLookupTables": { "<table address>": ["<address 0>", "<address 1>"] },
  "debitBounds": { "<instruction index>": "<upper bound in lamports>" },
  "policy": {
    "maxTotalOutflowLamports": "0",
    "minRentFloorLamports": "890880",
    "allowedPrograms": [
      "11111111111111111111111111111111",
      "ComputeBudget111111111111111111111111111111",
      "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
      "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb",
      "Stake11111111111111111111111111111111111111",
      "BPFLoaderUpgradeab1e11111111111111111111111"
    ],
    "enforceAllowlist": true,
    "blockAuthorityChanges": true,
    "blockAuthorityInit": true,
    "blockProgramUpgrades": true,
    "blockCloseAccount": true,
    "blockTokenApprovals": true,
    "blockTokenBurns": true,
    "blockUnresolvedAlt": true,
    "maxFeeLamports": "10000000",
    "tokenOutflowCaps": {}
  }
}
```

The policy shown is the default (`FIREWALL_DEFAULT_POLICY`). Its fields up to `blockUnresolvedAlt` equal Lean's `defaultPolicy`, checked by a test; `maxFeeLamports` and `tokenOutflowCaps` belong to the JS-only checks and are not in the Lean model. `tokenOutflowCaps` maps a mint address to a cap in that mint's base units (at most 16 mints); no mint is listed by default, so any token outflow from a protected account blocks. Every check is on and the lamport cap is zero, so each opt-out is a deliberate policy field. The default allowlist is the six programs this firewall decodes; `--allow` on the CLI replaces it. Unknown fields are rejected, so a misspelled flag cannot weaken the policy. `blockNonceWithAdmin` and `blockUnknownDiscriminants` are accepted only as `true`: those rules are always on.

### Wire format

- Framing: compact-u16 signature count, 64-byte signatures, message. The signature count must equal the header's `numRequiredSignatures`. Non-canonical compact-u16, trailing bytes, truncation, a fee payer used as a program, program ids outside the static keys, out-of-range account indexes, duplicate keys, empty lookup entries and more than 256 accounts all fail closed, following Agave's sanitize rules. Trailing bytes are stricter than Agave's RPC decoder, which ignores them.
- Versions: first message byte below `0x80` is legacy, `0x80` is v0, anything else is rejected. Mainnet also carries version-1 transactions (seen in `getTransaction` results in December 2026, fixture in `test/fixtures/mainnet-txs.json`); this decoder rejects them rather than guess their layout.
- v0 lookup tables: pass each table's full ordered address list in `addressLookupTables` (from `getAccountInfo`, decoded with `decodeAddressLookupTable`). Loaded keys follow static keys, writable lookups first, then readonly. A missing table leaves accounts unresolved and blocks by default.

Input limits, identical for the library, CLI and MCP (`FIREWALL_LIMITS`): 2048 decoded transaction bytes (2800 base64 or base58 characters, 4096 hex), 16 lookup tables of at most 256 addresses, 64 allowlisted programs, 16 tracked accounts, 64 debit bounds, 16 token caps, lamport and token amounts as decimal strings up to 2^64-1. HTTP callers should also cap the streamed body at 64 KB before parsing.

### What is classified

Discriminants, payload layouts and account counts were checked against the program sources cited in `src/tx-decoder.mjs`. Each recognised instruction must carry its full payload (including seeds, vectors and option tags) and its required accounts.

| Program | Instructions | Firewall kind |
| --- | --- | --- |
| System (u32 tag) | 0 CreateAccount, 3 CreateAccountWithSeed, 2 Transfer, 11 TransferWithSeed | lamport debit from the funder, amount from the data |
| | 13 CreateAccountAllowPrefund | authority change: it assigns an owner to account 0, which may already hold lamports. Also a debit of account 0's prior balance plus any funding from account 1, counted if either is tracked (state-dependent: the `debitBounds` entry is the caller's statement of what account 0 held) |
| | 5 WithdrawNonceAccount | lamport debit from the nonce account; its authority (account 4) also makes it count |
| | 1 Assign, 9 AllocateWithSeed, 10 AssignWithSeed, 7 AuthorizeNonceAccount | authority change (AllocateWithSeed also assigns the owner) |
| | 6 InitializeNonceAccount | authority initialisation |
| | 4 AdvanceNonceAccount | durable nonce |
| | 8 Allocate | other in the Lean model; the JS-only `signerAccountReshape` rule blocks it (and 1, 9, 10) when it targets a protected account |
| | 12 UpgradeNonceAccount | other |
| Loader-v3 (u32 tag) | 2 DeployWithMaxDataLen | authority initialisation, and a debit of ProgramData rent from the payer plus the drained buffer (account 3); counts if the payer, buffer or authority is tracked (state-dependent) |
| | 6 ExtendProgram | debit of rent from the payer (account 3, state-dependent) |
| | 5 Close | close, and a debit of the closed account's balance (state-dependent) |
| | 3 Upgrade | program upgrade, and a debit of the drained buffer (account 2) plus lamports spilled from ProgramData (account 0); counts if the buffer, ProgramData or authority is tracked (state-dependent) |
| | 4 SetAuthority, 7 SetAuthorityChecked | authority change |
| | 0 InitializeBuffer | authority initialisation |
| | 1 Write | other |
| Stake (u32 tag) | 4 Withdraw, 16 MoveStake, 17 MoveLamports | lamport debit from the stake account, amount from the data; the authority accounts also make it count |
| | 3 Split | authority change: the destination (account 1), which may already hold lamports, takes the source's authorities. Also a debit of the split amount from the source; if the destination is tracked, its prior balance is at stake too and the instruction needs `debitBounds` |
| | 7 Merge | close, and a debit of the whole source stake account (account 1, state-dependent) |
| | 1 Authorize, 8 AuthorizeWithSeed, 10 AuthorizeChecked, 11 AuthorizeCheckedWithSeed, 6 SetLockup, 12 SetLockupChecked | authority change (SetLockup can replace the custodian) |
| | 0 Initialize, 9 InitializeChecked | authority initialisation |
| | 2, 5, 13 to 15 | other |
| SPL Token and Token-2022 (u8 tag) | 3 Transfer | lamport debit of the full amount: the instruction names no mint, so a native-mint transfer cannot be ruled out without account state (worst-case bound) |
| | 12 TransferChecked | lamport debit only when the named mint is a native mint (`So111...112` or Token-2022's `9pan9b...XejP`) or unresolved; zero for any other mint. Use it as the stateless route for ordinary token transfers |
| | 9 CloseAccount, 38 WithdrawExcessLamports, 45 UnwrapLamports | close, and a debit of the account's lamports (state-dependent unless UnwrapLamports names an amount) |
| | 6 SetAuthority | authority change |
| | 5 Revoke | removes a delegate; allowed by default |
| | 0, 20 InitializeMint; 2, 19 InitializeMultisig | authority initialisation |
| | 1, 16, 18 InitializeAccount | allowed by default when, earlier in the transaction, the signer created that account with plain CreateAccount or CreateAccountWithSeed, owned by the same token program, paying at least the rent-exempt minimum for its size; otherwise authority initialisation. CreateAccountAllowPrefund never qualifies |
| | 4, 13 Approve; 8, 15 Burn | token approval, token burn |
| | 7, 10, 11, 14, 17, 21 to 24 | other |
| Token-2022 only | 26 sub-instruction 1 TransferCheckedWithFee | lamport debit under the same native-mint rule as TransferChecked, whatever the authority policy |
| | 25 InitializeMintCloseAuthority, 35 InitializePermanentDelegate | authority initialisation |
| | 29 Reallocate (payer is account 1), 31 CreateNativeMint (funder is account 0) | debit of rent from the payer (state-dependent) |
| | every other sub-instruction of the extension families 26 to 28, 30, 33, 34, 36, 37, 39 to 44, 46 | not decoded: unknown discriminant, always blocks |
| | 32 InitializeNonTransferableMint | other |
| ComputeBudget | 1 to 4 | `computeBudget` in the Lean model (no lamport debit); the JS-only `feeCap` rule prices 2 SetComputeUnitLimit and 3 SetComputeUnitPrice |

Any other discriminant on these programs, a payload shorter than its layout, a bad option tag or too few accounts is `unknownDiscriminant` and always blocks. That includes Token `Batch` (255), whose inner instructions are not decoded, and Token-2022 metadata and group interface instructions. Every other program is opaque: only the allowlist applies to it.

Authority policy: an authority change grants or replaces who controls an existing account, mint, nonce, stake account or program (`blockAuthorityChanges`). Revoking a token delegate only removes access and is allowed. An authority initialisation establishes one on a mint, multisig, buffer, program, nonce or stake account, or on a token account the signer did not just create (`blockAuthorityInit`). Both are on by default. Both always block when the transaction also advances a durable nonce.

### Rules

1. Durable nonce plus admin: any `AdvanceNonceAccount` together with any authority change, authority initialisation or program upgrade always blocks. A transaction whose first instruction is `AdvanceNonceAccount` uses the nonce in place of a recent blockhash, so it does not expire after about 150 slots and a pre-signed authority change stays valid until the nonce advances ([durable nonces](https://solana.com/developers/guides/advanced/introduction-to-durable-nonces)). `isDurableNonceTx` reports the index-0 case; the rule also fires at any other position.
2. Unknown or malformed instruction on a recognised program always blocks.
3. Unresolved lookup table (`blockUnresolvedAlt`), and a lamport debit naming any account behind an unresolved table (always).
4. Unquantified debit (always): a debit that counts against the tracked accounts but whose amount depends on on-chain state (the balance of an account being closed, merged, swept or drained by a program deploy or upgrade, ProgramData lamports spilled by an upgrade, or rent the payer funds) blocks until `debitBounds` gives an upper bound for that instruction index. The response lists each such instruction, its debited account and what is needed under `needsDebitBounds`. This is enforced whether or not closes, deploys or upgrades are permitted.
5. Program allowlist (`enforceAllowlist`).
6. Authority changes, authority initialisation, program upgrades, closes, merges and lamport sweeps, token approvals, token burns (each behind its policy flag). Every such instruction is also flagged in `instructions[].flags` regardless of policy.
7. Outflow cap: lamports debited by the debit kinds above must not exceed `maxTotalOutflowLamports` when the debited account or any controlling authority of the instruction is the signer or in `trackedAccounts`. Other debits appear in `otherAccountOutflows`.
8. Rent floor: the signer must keep `max(minRentFloorLamports, 890880)` lamports after the debits from its own account. If `signerBalanceLamports` is not supplied, any lamport debit from the signer blocks.

Rules 1 to 8 are the Lean model (`AgentGuard.Firewall.violations`). The JS adds three rules after them, which are tested but not proved and do not appear in the `leanSnippet` (their `violations[].theorem` is `null`). "Protected" means the signer and `trackedAccounts`; with no `signer` given, every signer of the message.

9. Token outflow (`tokenOutflow`, always on): Transfer, TransferChecked, TransferCheckedWithFee, Approve, ApproveChecked, Burn and BurnChecked whose token account or authority (or a multisig signer) is protected are summed per mint in token base units and must stay within that mint's `tokenOutflowCaps` entry. A mint with no entry blocks. Plain Transfer and Approve name no mint, so they always block: use the Checked forms. SetAuthority of AccountOwner or CloseAccount by a protected authority hands over the whole account, so it always blocks. Native-mint transfers stay under the lamport cap instead. Each counted instruction is listed in `tokenOutflows`. CloseAccount needs no extra rule: a non-native token account must be empty to close, and its lamports already need a `debitBounds` entry.
10. Fee cap (`feeCap`): when the fee payer is protected, the fee (5000 lamports per signature, plus the compute unit price times the unit limit, taking 1,400,000 units when no limit is set) must not exceed `maxFeeLamports` (default 0.01 SOL), and the fee plus the signer's outflow must leave the rent floor. The fee is reported as `feeLamports`.
11. Signer account reshape (`signerAccountReshape`, always on): System Allocate, AllocateWithSeed, Assign or AssignWithSeed on a protected account blocks, because a wallet with data or a non-System owner can no longer pay fees.

### Proven

The theorems below are about the Lean model, rules 1 to 8. `allowed_outflow_within_cap` and `adding_instructions_never_unblocks` cover lamports only. Rules 9 to 11 (token units per mint, fees, Allocate/Assign on a protected account) are JS-only and not proved; with them the JS verdict is never more permissive than the Lean verdict, because they only add violations.

`AgentGuard.WireFormat` (4 theorems) and `AgentGuard.Firewall` (7 theorems):

| Theorem | Statement |
| --- | --- |
| `compact_u16_roundtrip` | `n <= 65535 -> decodeCompactU16 (encodeCompactU16 n ++ rest) = some (n, (encodeCompactU16 n).length)` |
| `compact_u16_canonical` | `decodeCompactU16 bs = some (n, len) -> bs.take len = encodeCompactU16 n /\ n <= 65535` |
| `message_version_dispatch_sound` | legacy iff `b0 < 128`, v0 iff `b0 = 128`, rejected iff `128 < b0` |
| `alt_index_bounds_sound` | an index resolves iff it is below static plus loaded key count; static keys keep their positions |
| `durable_nonce_with_admin_blocked` | advance nonce and an authority change, authority initialisation or upgrade in one transaction -> `evalFirewall p tx = false`, for every policy |
| `unknown_discriminant_blocked` | an `unknownDiscriminant` instruction -> `evalFirewall p tx = false`, for every policy |
| `unlisted_program_blocked` | allowlist on and an unlisted program -> `evalFirewall p tx = false` |
| `authority_operations_blocked` | an authority change with `blockAuthorityChanges`, or an authority initialisation with `blockAuthorityInit` -> `evalFirewall p tx = false` |
| `allowed_outflow_within_cap` | allowed -> tracked outflow <= cap, and the signer keeps at least 890880 and at least `minRentFloorLamports` of its supplied balance (or pays nothing if no balance was supplied) |
| `allowed_debit_within_cap` | allowed -> every instruction the model classifies as a debit kind, whose debited account or a controller (authority, buffer or ProgramData) is tracked, carries an amount, and that amount is <= cap. The amount is either read from the instruction bytes or taken from the caller's `debitBounds`. It does not prove that the classifier finds every debit, or that a caller bound covers the real balance |
| `adding_instructions_never_unblocks` | allowed -> every sub-list of its instructions is allowed |

Each response carries a `leanSnippet` that restates the classified transaction and policy in Lean and checks the verdict with the kernel (`lake env lean snippet.lean` from this package). A mutation test weakens one definition at a time and requires the kernel to reject the named theorem above, after first compiling the unmodified sources.

### Trusted, not proven

- The JS byte decoder and classifier in `src/tx-decoder.mjs`. They are tested against Lean-generated compact-u16 and version vectors, the Lean policy and kind sets on shared vectors (`test/fixtures/firewall-vectors.json`), Agave's own decoding of real mainnet legacy and v0 transactions (RPC `json` encoding, `test/fixtures/mainnet-txs.json`), a recorded `@solana/web3.js` corpus of legacy, v0 and multi-table transactions with malformed variants (`test/fixtures/web3-corpus.json`, regenerated by `scripts/generate-web3-corpus.mjs` from a scratch install; web3.js is not a dependency), spec-built fixtures and a mutation fuzz run.
- `signerBalanceLamports`, `debitBounds` and lookup table contents come from the caller and are trusted as given. A `debitBounds` entry below the real balance of an account being closed, merged or drained understates the outflow, and the verdict then holds only for the bound supplied.
- Inner (CPI) instructions are not seen. An allowed opaque program can move anything the transaction lets it touch, including the signer's lamports through a CPI to the System program. Keep the allowlist on.
- Not in the Lean model: fees, token amounts of non-native mints, and Allocate/Assign on a protected account. The JS checks them (rules 9 to 11), tested but not proved. Token caps rely on the mint named in the instruction; the decimals byte of a Checked instruction is not compared to the mint, and token amounts moved by a CPI are not seen. The fee estimate does not include precompile signature fees (those programs are outside the default allowlist).

## Complete Theorem Index (46 Proven Theorems across 7 Modules)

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

### `AgentGuard.WireFormat` (4 theorems) and `AgentGuard.Firewall` (7 theorems)

Listed with statements in [Transaction Firewall](#transaction-firewall).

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
