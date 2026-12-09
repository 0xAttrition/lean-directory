# `@leansvm/mint-proof`

`@leansvm/mint-proof` reads Solana SPL Token and Token-2022 mint accounts, Token-2022 TLV extensions, pump.fun `BondingCurve` accounts and pump.fun fee-sharing (`SharingConfig`) accounts, and reports facts and named flags about them. It can also emit a standalone Lean 4 certificate for the observed account.

- **Lean 4 library (`MintProof`)**: 37 public theorems in 5 modules on `leanprover/lean4:v4.36.0`, no Mathlib, no `sorry`, no custom `axiom`. `#print axioms` on every public theorem shows only `propext`, `Classical.choice` and `Quot.sound` (checked by `test/transfer-fee.test.mjs`).
- **JavaScript (`src/index.mjs`, `src/pda.mjs`)**: ESM for Node 24 and Cloudflare Workers, no runtime dependencies. The JS decoders mirror the Lean definitions; the JS is what runs on a live request.
- **CLI (`bin/cli.mjs`)**: inspects a mint over RPC, prints facts and flags, writes the certificate (`--emit-lean`) and compiles it with the local Lean kernel (`--verify`).

## What is checked by the kernel, and what is trusted

The Lean kernel checks the theorems below about our model of the account layouts and of the Token-2022 and pump.fun rules. A live response is computed by the JS mirror from bytes an RPC node returned. The kernel checks a specific account only when you compile its certificate (`includeLean` / `--verify`), and even then it checks the predicates on the observed values: the bytes themselves are RPC data and are trusted.

Trusted, not proven:

- RPC node honesty at the reported slot (commitment `confirmed`). No signatures, bank hashes or Merkle proofs are checked.
- That the Lean model matches the deployed SPL Token, Token-2022 and pump.fun programs (`applyMintTo`, `applySetTransferFee`, `applyAdminUpdate`, `applyBondingBuy` are models, not compiled SBF code).
- Parity between the JS decoders and the Lean definitions (the JS is stricter in places: it also rejects a fee-sharing status byte above 1 and fixed-size extension payloads of the wrong length).
- The pump.fun `SharingConfig` layout and PDA seeds, taken from pump.fun's published IDL and confirmed against three live accounts (the probe notes are kept privately). The PDA itself is derived in JS (`src/pda.mjs`, SHA-256 via WebCrypto); Lean takes the expected address as an input.
- Future program upgrades, holder concentration, liquidity, and anything else outside the inspected accounts.

## Account layouts

### SPL Token / Token-2022 mint (82-byte base)

| Bytes | Type | Field |
| --- | --- | --- |
| `0..3` | `u32 LE` | `mintAuthorityOption` (`0` = none, `1` = some) |
| `4..35` | `[u8; 32]` | `mintAuthority` |
| `36..43` | `u64 LE` | `supply` |
| `44` | `u8` | `decimals` |
| `45` | `u8` | `isInitialized` |
| `46..49` | `u32 LE` | `freezeAuthorityOption` |
| `50..81` | `[u8; 32]` | `freezeAuthority` |

The account owner must be SPL Token or Token-2022 (`INVALID_MINT_OWNER`, HTTP 422 otherwise). SPL Token mints are exactly 82 bytes. Token-2022 mints are 82 bytes, or longer with `AccountType::Mint` (`1`) at byte 165; anything else (for example a 165-byte token account) is `MALFORMED_MINT` (422).

### Token-2022 TLV area (bytes `166..`)

Entries are `[u16 LE type][u16 LE length][value]`, ending at the buffer end or at type `0`. Tags come from `ExtensionType` in `solana-program/token-2022` (`interface/src/extension/mod.rs`, read 3 Dec 2026): `1..28` are known. Any other tag, including `35`, is reported as unknown. `35` is the `InitializePermanentDelegate` instruction tag, not an extension type; versions before 0.3.0 wrongly treated it as `PermanentDelegate`.

Decoded payloads and flags:

| Type | Extension | Payload | Flag (when) |
| --- | --- | --- | --- |
| `1` | `TransferFeeConfig` | 108 B: config authority (32), withdraw authority (32), withheld `u64`, older fee, newer fee (each `epoch u64`, `maximumFee u64`, `bps u16`) | `transfer_fee_active` (fee in force > 0), `scheduled_transfer_fee` (a higher fee starts at a later epoch), `transfer_fee_authority_active` |
| `3` | `MintCloseAuthority` | 32 B authority | `mint_close_authority_active` |
| `6` | `DefaultAccountState` | 1 B (`0` uninitialized, `1` initialized, `2` frozen) | `default_account_state_frozen` |
| `9` | `NonTransferable` | 0 B | `non_transferable` |
| `12` | `PermanentDelegate` | 32 B delegate | `permanent_delegate_active` |
| `14` | `TransferHook` | 32 B authority, 32 B program id | `transfer_hook_active`; `transfer_hook_authority_active` when an authority is set with no program yet |
| `26` | `Pausable` | 32 B authority, 1 B paused | `mint_paused`, `pause_authority_active` |
| other unknown | | | `unknown_token2022_extension` |

All-zero 32-byte authorities mean "none" (`MaybeNull<Pubkey>`). The active transfer fee follows `get_epoch_fee`: the newer fee applies once the current epoch is at least `newer.epoch`; the current epoch comes from one `getEpochInfo` call, made only when a `TransferFeeConfig` is present.

`extensionScanStatus` is `malformed`, else `unknown-extensions`, else `flagged` (any of types 1, 3, 6, 9, 12, 14, 26 present, mirroring `isDangerousExtensionType`), else `clean`.

### pump.fun `SharingConfig` (fees program `pfeeUxB6jkeY1Hxd7CsFCAjcbHA9rWtchMGdZ6VojVZ`)

| Bytes | Type | Field |
| --- | --- | --- |
| `0..7` | `[u8; 8]` | discriminator `[216, 74, 9, 0, 56, 140, 93, 75]` |
| `8` | `u8` | `bump` |
| `9` | `u8` | `version` |
| `10` | `u8` | `status` (`0` paused, `1` active) |
| `11..42` | `[u8; 32]` | `mint` |
| `43..74` | `[u8; 32]` | `admin` |
| `75` | `u8` | `adminRevoked` |
| `76..79` | `u32 LE` | shareholder count (at most 10) |
| `80 + 34*i ..` | `[u8; 32]` + `u16 LE` | shareholder address and bps |

The checked address is the PDA `["sharing-config", mint]` under the fees program. A config is used only if it sits at that address, is owned by the fees program, starts with the discriminator, decodes, and its `mint` equals the queried mint. `feeConfigStatus` is `valid`, `absent` (no account), `invalid` with a reason (`non-canonical-address`, `wrong-owner`, `bad-discriminator`, `malformed`, `wrong-mint`), `fetch-failed` (served from the offline snapshot), or `unknown` (only if the seeds were unconfirmed). A caller-supplied `feeConfigAddress` that is not the canonical PDA is never fetched and is reported `invalid: non-canonical-address`.

### pump.fun `BondingCurve` (81 bytes minimum)

Discriminator `[23, 183, 248, 55, 96, 216, 172, 96]`, then `virtualTokenReserves`, `virtualSolReserves`, `realTokenReserves`, `realSolReserves`, `tokenTotalSupply` (each `u64 LE`, bytes `8..47`), `complete` (`48`) and `creator` (`49..80`).

## Theorems (37 public, counted from `MintProof/*.lean`)

### `MintProof/Layout.lean` (1)
- `readBytes_size`: a successful `readBytes bytes off len` returns exactly `len` bytes.

### `MintProof/Safety.lean` (16)
- `mint_authority_revoked_iff`, `freeze_authority_revoked_iff`: the revoked predicates hold iff the COption tag is `0`.
- `mint_authority_revoked`, `freeze_authority_revoked`: a revoked authority rules out minting / freezing.
- `mint_initialized_valid`: a decoded mint came from at least 82 bytes, has 32-byte authorities, and `isInitialized` iff byte 45 is non-zero.
- `safe_mint_implies_fixed_supply`, `mint_safety_sound`: a mint with both authorities revoked has fixed supply under `MintTo` and cannot freeze accounts.
- `fee_shares_valid_sum`, `shareholder_bps_le_total`, `fee_shares_sum_valid_bounded`, `empty_shares_sum_zero`, `single_shareholder_full_bps`: shareholder bps arithmetic.
- `fee_admin_locked`, `fee_admin_locked_immutable`: with the admin revoked, admin updates change nothing.
- `combined_launch_safety`: the mint and fee-config properties together.
- `fee_config_binding_sound`: a fee-sharing config passing `feeConfigBindingValid` is owned by the expected program, sits at the expected address, and decodes to a config for the queried mint.

### `MintProof/Curve.lean` (6)
- `curve_complete_iff`, `curve_decoded_layout_valid`, `curve_active_has_reserves`, `curve_supply_positive_valid`, `curve_graduated_no_bonding_trades`, `curve_safe_sound`.

### `MintProof/Extensions.lean` (7)
- `no_dangerous_extensions_iff`: no dangerous extension iff every entry is non-dangerous.
- `permanent_delegate_unsafe`, `transfer_fee_unsafe`, `default_account_state_unsafe`: a list containing type 12, 1 or 6 is not free of dangerous extensions.
- `transfer_hook_flagged`: type 14 is dangerous, is listed by `dangerousExtensions`, and fails the check.
- `unknown_extension_blocks_clean_classification`: any entry with an unknown tag (such as `35`) sets `hasUnknownExtensions` and makes `isStrictToken2022Safe` false.
- `strict_token2022_safety_sound`: a strictly clean Token-2022 mint is initialized, has both authorities revoked and fixed supply, carries only known tags, and has none of types 1, 3, 6, 9, 12, 14, 26.

### `MintProof/TransferFee.lean` (7)
- `transfer_fee_config_payload_size`: a decoded `TransferFeeConfig` payload is exactly 108 bytes with 32-byte authorities.
- `transfer_fee_bounded`: with bps at most 10,000, the fee is at most `maximumFee` and at most the amount (fee = `min(ceil(amount * bps / 10000), maximumFee)`, as in `calculate_fee`).
- `transfer_net_plus_fee_exact`: credit what you received. The recipient gets `amount - fee`, `received + fee = amount`, and when the fee is positive `received < amount`, so a program that credits the sent amount for a Token-2022 deposit over-credits by the fee.
- `scheduled_fee_detected`: when the current fee charges nothing (0 bps or a 0 cap) and the scheduled fee has positive bps and a positive cap, every transfer now pays 0 and every positive transfer at or after `newer.epoch` pays a positive fee. The API treats a 0 cap as no fee in both the active and the scheduled flags.
- `fee_authority_revoked_immutable`: with the fee authority revoked, `SetTransferFee` changes nothing.
- `set_transfer_fee_delayed_two_epochs`: after an accepted `SetTransferFee` at epoch `e`, epochs `e` and `e + 1` charge the fee that was effective at `e`. A pending schedule that had not started by `e` is replaced, so a fee due at `e + 1` under the old config can be cancelled. The theorem assumes `e + 2 < 2^64`; at the u64 limit the program saturates and the theorem says nothing.
- `transfer_fee_safe_sound`: a config with zero fees in both slots and no authority charges 0 at every epoch and cannot be changed.

Mutations in `mutations/` (dropping the revoked-authority guard in `SetTransferFee`, dropping the `maximumFee` cap) are rejected by the kernel; the test suite checks this.

## JavaScript API

The package is not published to npm yet; import from `packages/mint-proof/src/index.mjs`.

```js
import { inspectLiveMint, buildMintReport, evaluateFeeConfig } from './src/index.mjs';

// One getMultipleAccounts call (mint + canonical SharingConfig PDA), plus getEpochInfo
// only for transfer-fee mints. Never retries; HTTP 429 returns errorCode RPC_RATE_LIMITED.
const report = await inspectLiveMint('2b1kV6DkPAnxd5ixfnxCpjxmKwqjjaYmCZfHsFu24GXo', {
  rpcUrl: 'https://api.mainnet-beta.solana.com',
  fallback: 'none', // default 'snapshot' serves bundled bytes for USDC/BONK/JUP/WIF on an outage
  includeLean: true // adds leanSource
});
// report: { ok, apiVersion: 'v1', address, slot, epoch, program, source, extensionScanStatus,
//           feeConfigStatus, summary, mint, extensions, pumpFeeSharing, flags, proven, trusted }
// errors: { ok: false, errorCode, httpStatus, retryAfter? } with codes INVALID_ADDRESS (400),
//         MINT_NOT_FOUND (404), INVALID_MINT_OWNER / MALFORMED_MINT (422),
//         RPC_RATE_LIMITED / RPC_UNAVAILABLE (503)
```

`buildMintReport` builds the same report from bytes you already fetched, and `evaluateFeeConfig` runs the fee-config binding on its own. Payload decoders (`decodeTransferFeeConfig`, `decodePermanentDelegate`, `decodeMintCloseAuthority`, `decodeDefaultAccountState`, `decodeTransferHook`, `decodePausable`), fee helpers (`calculateTransferFee`, `getEpochFee`) and PDA helpers (`findProgramAddress`, `isOnCurve`, `deriveSharingConfigAddress`) are exported too.

There is no pass/fail verdict. Each flag carries an `id`, a `severity` (`info`, `warning`, `high`, `critical`), the related theorem and a factual detail; the caller's policy decides what to do with them.

## CLI

```bash
node bin/cli.mjs BONK                                  # preset or any mint address
node bin/cli.mjs <mint> --strict                       # no snapshot fallback on RPC failure
node bin/cli.mjs <mint> --emit-lean cert.lean --verify # write and compile the certificate
node bin/cli.mjs <mint> --json                         # the v1 report as JSON
```

## Tests

```bash
lake build
node --test test/*.test.mjs
MINT_PROOF_LIVE=1 node --test test/transfer-fee.test.mjs   # adds 3 live mainnet mints (read-only RPC)
```

The suite covers binary edge cases, the TLV decoders, tag 35 and other unknown tags, Fix 1 regressions (wrong owner, wrong mint, substituted config, absent, fetch failure, non-mint owner), fee maths against `calculate_fee` vectors and 2,000 random cases, scheduled fees, 20 PDA vectors cross-checked against `@solana/web3.js`, a real mainnet `SharingConfig` and a real Token-2022 mint (PYUSD) as fixtures, single-call 429 handling, the axiom audit, the mutation files, and `lean --stdin` compilation of generated certificates.

## License

MIT
