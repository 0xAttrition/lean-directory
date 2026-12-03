# `@leansvm/mint-proof`

`@leansvm/mint-proof` decodes Solana SPL Token / Token-2022 `Mint` accounts, Token-2022 TLV extensions, pump.fun `BondingCurve` accounts, and pump.fun `FeeSharingConfig` accounts, then emits standalone Lean 4 proofs that the Lean 4 kernel checks directly.

- **Lean 4 library (`MintProof`)**: 29 kernel-checked theorems on pure Lean 4 (`leanprover/lean4:v4.36.0`), zero Mathlib dependency, zero `sorry`, zero custom `axiom`.
- **JavaScript runtime (`src/index.mjs`)**: Pure ESM for Node 24 and Cloudflare Workers, zero external runtime dependencies.
- **CLI (`bin/cli.mjs`)**: Inspects live Solana RPC accounts, emits standalone `.lean` proofs (`--emit-lean`), verifies them through the local Lean 4 kernel (`--verify`), and outputs machine-readable CI JSON (`--json`).

## Binary Account Layouts

### 1. SPL Token / Token-2022 Mint (82-byte base layout)

| Byte Offset | Size | Type | Field | Semantics |
| --- | --- | --- | --- | --- |
| `0..3` | 4 | `u32 LE` | `mintAuthorityOption` | `0` = `COption::None` (revoked), `1` = `COption::Some` (active) |
| `4..35` | 32 | `[u8; 32]` | `mintAuthority` | Mint authority public key (active when option is `1`) |
| `36..43` | 8 | `u64 LE` | `supply` | Current raw token supply (`0` to `2^64 - 1`) |
| `44` | 1 | `u8` | `decimals` | Base-10 decimal places |
| `45` | 1 | `u8` | `isInitialized` | `0` = uninitialized, `1` = initialized |
| `46..49` | 4 | `u32 LE` | `freezeAuthorityOption` | `0` = `COption::None` (revoked), `1` = `COption::Some` (active) |
| `50..81` | 32 | `[u8; 32]` | `freezeAuthority` | Freeze authority public key (active when option is `1`) |

### 2. Token-2022 TLV Extension Area (accounts > 165 bytes)

| Byte Offset | Size | Type | Field | Semantics |
| --- | --- | --- | --- | --- |
| `0..81` | 82 | Base Mint | Base layout | Identical to SPL Token Mint above |
| `82..164` | 83 | `[u8; 83]` | Padding | Zero padding up to SPL Token Account length (165 bytes) |
| `165` | 1 | `u8` | `AccountType` | `1` = `AccountType::Mint` (any other value is flagged malformed) |
| `166..` | Variable | TLV stream | `[u16 LE type][u16 LE len][len bytes value]` | Terminates at end-of-buffer or `type = 0` (`Uninitialized`) |

Flagged dangerous Token-2022 extension types:

| TLV Type ID | Extension Name | Risk |
| --- | --- | --- |
| `1` | `TransferFeeConfig` (Transfer Fee) | Protocol-level fee can tax every transfer |
| `6` | `DefaultAccountState` (Default Account State) | New holder accounts can initialize frozen |
| `12` | `PermanentDelegate` (canonical SPL TLV tag) | Delegate can transfer or burn tokens from any holder account |
| `14` | `TransferHook` (Transfer Hook) | External program executes on every transfer and can revert moves |
| `35` | `PermanentDelegate` (tag `35`) | Delegate can transfer or burn tokens from any holder account |

Both type `35` and the canonical SPL Token-2022 TLV tag `12` are flagged as `PermanentDelegate` in Lean (`MintProof/Extensions.lean`) and JS (`scanToken2022Extensions`).

### 3. pump.fun `BondingCurve` (81 bytes minimum)

| Byte Offset | Size | Type | Field | Semantics |
| --- | --- | --- | --- | --- |
| `0..7` | 8 | `[u8; 8]` | `discriminator` | Anchor `sha256("account:BondingCurve")[0..8]` = `[23, 183, 248, 55, 96, 216, 172, 96]` |
| `8..15` | 8 | `u64 LE` | `virtualTokenReserves` | Virtual token reserve balance |
| `16..23` | 8 | `u64 LE` | `virtualSolReserves` | Virtual SOL reserve balance (lamports) |
| `24..31` | 8 | `u64 LE` | `realTokenReserves` | Remaining real token reserves on the curve |
| `32..39` | 8 | `u64 LE` | `realSolReserves` | Accumulated real SOL reserves (lamports) |
| `40..47` | 8 | `u64 LE` | `tokenTotalSupply` | Total token supply for the curve |
| `48` | 1 | `u8` | `complete` | `0` = active bonding curve, `1` = graduated to AMM |
| `49..80` | 32 | `[u8; 32]` | `creator` | Creator public key (trailing bytes such as mayhem flag are permitted) |

### 4. pump.fun `FeeSharingConfig` (80-byte header + 34-byte entries)

| Byte Offset | Size | Type | Field | Semantics |
| --- | --- | --- | --- | --- |
| `0..7` | 8 | `[u8; 8]` | `discriminator` | `[216, 74, 9, 0, 56, 140, 93, 75]` |
| `10` | 1 | `u8` | `active` | Non-zero = active fee config |
| `11..42` | 32 | `[u8; 32]` | `mint` | Target mint public key |
| `43..74` | 32 | `[u8; 32]` | `admin` | Fee config admin public key |
| `75` | 1 | `u8` | `adminRevoked` | Non-zero = admin permanently revoked (immutable split) |
| `76..79` | 4 | `u32 LE` | `shareholderCount` | Number of shareholder entries (0 to 10; values > 10 are rejected) |
| `80 + 34*i .. +31` | 32 | `[u8; 32]` | `shareholders[i].pubkey` | Recipient public key |
| `80 + 34*i + 32..33` | 2 | `u16 LE` | `shareholders[i].bps` | Share in basis points (valid total = `10000`) |

## Verified Theorem Index (29 Theorems)

Every theorem below is checked by Lean 4 with zero `sorry` and zero custom axioms.

### `MintProof/Layout.lean` (1 theorem)
- `readBytes_size`: Every successful `readBytes bytes off len = some out` produces a buffer with `out.size = len`.

### `MintProof/Safety.lean` (15 theorems)
- `mint_authority_revoked_iff`: `isMintAuthorityRevoked m = true ↔ m.mintAuthorityOption = 0`.
- `freeze_authority_revoked_iff`: `isFreezeAuthorityRevoked m = true ↔ m.freezeAuthorityOption = 0`.
- `mint_authority_revoked`: Revoked mint authority implies `¬ canMintTokens m`.
- `freeze_authority_revoked`: Revoked freeze authority implies `¬ canFreezeAccount m`.
- `mint_initialized_valid`: Successful `decodeMintAccount` guarantees `bytes.size ≥ 82`, 32-byte authority buffers, and `isInitialized = true ↔ isInitializedRaw ≠ 0`.
- `safe_mint_implies_fixed_supply`: Under `isMintSafe m = true`, `(applyMintTo m amount).supply = m.supply` for all `amount : UInt64`.
- `fee_shares_valid_sum`: `hasValidFeeShares cfg = true` implies `totalBps cfg.shareholders = 10000`.
- `shareholder_bps_le_total`: Every member `s ∈ shares` satisfies `s.bps.toNat ≤ totalBps shares`.
- `fee_shares_sum_valid_bounded`: When `totalBps shares = 10000`, every shareholder satisfies `s.bps.toNat ≤ 10000`.
- `fee_admin_locked`: When `cfg.adminRevoked = true`, `applyAdminUpdate cfg newAdmin newShares = cfg`.
- `fee_admin_locked_immutable`: Under `isFeeConfigSafe cfg = true`, `applyAdminUpdate` leaves `admin`, `shareholders`, and the `10000` bps sum unchanged.
- `empty_shares_sum_zero`: `totalBps [] = 0`.
- `single_shareholder_full_bps`: A valid single-shareholder config assigns all `10000` bps to that shareholder.
- `mint_safety_sound`: `isMintSafe m = true` implies initialized, both options equal `0`, `¬ canMintTokens m`, and `¬ canFreezeAccount m`.
- `combined_launch_safety`: `isLaunchSafe m cfg = true` implies fixed supply under `applyMintTo`, no account freezing, active fee config, immutable admin/shareholders, and `totalBps = 10000`.

### `MintProof/Curve.lean` (6 theorems)
- `curve_complete_iff`: Successful `decodeBondingCurve` sets `c.complete = true ↔ c.completeRaw ≠ 0`.
- `curve_decoded_layout_valid`: Successful `decodeBondingCurve` guarantees `bytes.size ≥ 81` and `c.creator.size = 32`.
- `curve_active_has_reserves`: `hasActiveReserves c = true` implies `c.complete = false`, strictly positive virtual/real reserves, and `canBondingTrade c`.
- `curve_supply_positive_valid`: `hasValidSupply c = true` implies `c.tokenTotalSupply.toNat > 0` and `c.realTokenReserves.toNat ≤ c.tokenTotalSupply.toNat`.
- `curve_graduated_no_bonding_trades`: When `c.complete = true`, `¬ canBondingTrade c` and `applyBondingBuy c solIn tokenOut = c`.
- `curve_safe_sound`: `isCurveSafe c = true` implies valid positive supply and either `c.complete = true` or `canBondingTrade c`.

### `MintProof/Extensions.lean` (7 theorems)
- `no_dangerous_extensions_iff`: `hasNoDangerousExtensions exts = true ↔ ∀ e ∈ exts, isDangerousExtension e = false`.
- `permanent_delegate_unsafe`: Any list containing Permanent Delegate (`extPermanentDelegate = 35`) yields `hasNoDangerousExtensions exts = false`.
- `permanent_delegate_tlv_unsafe`: Any list containing canonical TLV Permanent Delegate (`extPermanentDelegateTlv = 12`) yields `hasNoDangerousExtensions exts = false`.
- `transfer_hook_flagged`: Any list containing Transfer Hook (`extTransferHook = 14`) classifies `e` as dangerous, includes `e ∈ dangerousExtensions exts`, and yields `hasNoDangerousExtensions exts = false`.
- `transfer_fee_unsafe`: Any list containing Transfer Fee (`extTransferFee = 1`) yields `hasNoDangerousExtensions exts = false`.
- `default_account_state_unsafe`: Any list containing Default Account State (`extDefaultAccountState = 6`) yields `hasNoDangerousExtensions exts = false`.
- `strict_token2022_safety_sound`: `isStrictToken2022Safe m exts = true` implies initialized mint, revoked mint and freeze authorities, fixed supply under `applyMintTo`, no minting/freezing, and absence of Permanent Delegate (`35`/`12`), Transfer Fee (`1`), Default Account State (`6`), and Transfer Hook (`14`).

## CLI Usage

```bash
# Inspect a mainnet preset or arbitrary mint address
node bin/cli.mjs BONK

# Write a standalone Lean 4 proof to disk
node bin/cli.mjs BONK --emit-lean bonk-proof.lean

# Run the local Lean 4 kernel on the generated proof and report exit code + elapsed ms
node bin/cli.mjs BONK --verify

# Machine-readable CI output (combine with --verify to gate CI on kernel exit 0)
node bin/cli.mjs EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v --verify --json

# Custom RPC and optional pump.fun FeeSharingConfig inspection
node bin/cli.mjs <mint-address> --rpc https://api.mainnet-beta.solana.com --fee-config <fee-config-address> --verify
```

Supported preset shortcuts: `USDC`, `BONK`, `JUP`, `WIF`. When the configured RPC is unreachable, those four presets fall back explicitly with `source: "cached-snapshot"` and `fallbackReason`. Non-preset addresses return an error.

## Programmatic JavaScript API

The package is not published to npm yet. Until it is, import from `packages/mint-proof/src/index.mjs` in this repo.

```js
import {
  PRESET_MINTS,
  decodeMintAccount,
  scanToken2022Extensions,
  decodeBondingCurve,
  decodeFeeSharingConfig,
  generateLeanProof,
  inspectLiveMint
} from '@leansvm/mint-proof';

// 1. Live RPC inspection + automatic Token-2022 TLV scan + Lean 4 proof emission
const report = await inspectLiveMint('DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263');
console.log(report.checks);
console.log(report.extensionsDecoded); // populated for Token-2022 mints
console.log(report.leanSource);

// 2. Direct binary decoders (Uint8Array / Buffer / ArrayBuffer)
const mint = decodeMintAccount(mintBytes);
const tlv = scanToken2022Extensions(token2022MintBytes);
const curve = decodeBondingCurve(bondingCurveBytes);
const feeCfg = decodeFeeSharingConfig(feeSharingBytes);

// 3. Standalone Lean 4 proof generation (zero imports, compiles with `lean --stdin`)
const leanSource = generateLeanProof({
  mint: 'DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263',
  programLabel: 'Token-2022',
  mintDecoded: mint,
  extensionsDecoded: tlv,
  feeConfigDecoded: feeCfg,
  bondingCurveDecoded: curve,
  slot: 481234567
});
```

## Security Scope

### What this proves
- Exact binary decoding of SPL Token / Token-2022 `Mint` base bytes (`0..81`), Token-2022 TLV headers (`165..`), pump.fun `BondingCurve` bytes (`0..80`), and pump.fun `FeeSharingConfig` bytes (`0..79` plus up to 10 shareholder entries).
- That within the modeled SPL Token, Token-2022, and pump.fun state transitions (`applyMintTo`, `applyAdminUpdate`, `applyBondingBuy`), revoked authorities prevent supply inflation, account freezing, admin reassignment, and post-graduation bonding buys.
- That a Token-2022 mint passing `isStrictToken2022Safe` contains zero Permanent Delegate (`35` or `12`), Transfer Fee (`1`), Default Account State (`6`), or Transfer Hook (`14`) TLV entries.
- That every generated `.lean` certificate type-checks in the Lean 4 kernel for the concrete account state decoded at the reported slot.

### What this does NOT prove
- **RPC honesty or consensus finality**: The proof binds to the account bytes returned by the RPC node at the observed slot. It does not verify Solana validator signatures, Merkle proofs, or bank hashes.
- **Rust / SBF bytecode equivalence**: The Lean models (`applyMintTo`, `applyAdminUpdate`, `applyBondingBuy`) formalize the on-chain program semantics rather than verifying compiled Solana eBPF/SBF binaries.
- **Off-account economic risks**: A mint with revoked authorities and no dangerous extensions can still have concentrated holder supply, thin DEX liquidity, or ruggable LP tokens.
- **Future program upgrades**: Upgradeable Solana programs (if their upgrade authority is not revoked) could change runtime behavior after the inspected slot.
- **Uncataloged extensions**: Benign or future Token-2022 extension IDs outside `{1, 6, 12, 14, 35}` are recorded by offset and type ID but not flagged dangerous unless explicitly listed above.

## Verification Steps

Build the Lean 4 library from a clean state (requires Lean 4 via `elan`):

```bash
lake clean && lake build
```

Run the full Node.js test suite (25 tests covering binary edge cases, TLV scanning, bonding curves, fee configs, 50-case deterministic fuzzing, real `lean --stdin` kernel checks, and CLI `--verify` / `--json` / `--emit-lean`):

```bash
node --test
```

## License

MIT
