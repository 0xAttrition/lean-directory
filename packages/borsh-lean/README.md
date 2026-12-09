# `@leansvm/borsh-lean`

Lean 4 verified little-endian Borsh codecs and Solana wire-format decoders paired with a zero-dependency JavaScript ESM runtime.

The Lean library compiles against pure Lean 4 core (`leanprover/lean4:v4.36.0`) with no Mathlib dependency, no `sorry`, no custom `axiom`, and 36 proven public theorems across `BorshLean.Primitives`, `BorshLean.Solana`, `BorshLean.Solana.ProgramData` and `BorshLean.Elf64`.

## Byte layouts

### Primitives (`BorshLean.Primitives`)

| Type | Width (bytes) | Byte order / encoding | Rejection rules |
| --- | --- | --- | --- |
| `u8` | 1 | `[b0]` | Empty input |
| `u16` | 2 | Little-endian `[b0, b1]` (`b0 + 256 * b1`) | Length `< 2` |
| `u32` | 4 | Little-endian `[b0, b1, b2, b3]` | Length `< 4` |
| `u64` | 8 | Little-endian `[b0 .. b7]` | Length `< 8` |
| `Bool` | 1 | `[0]` for `false`, `[1]` for `true` | Empty input or any byte `∉ {0, 1}` |

### Solana wire types (`BorshLean.Solana`)

| Type | Width (bytes) | Layout | Rejection rules |
| --- | --- | --- | --- |
| `COptionPubkey` (`None`) | 36 | `[0, 0, 0, 0]` + 32 zero bytes | Length `< 36` |
| `COptionPubkey` (`Some pk`) | 36 | `[1, 0, 0, 0]` + 32-byte `Pubkey` | Length `< 36` or `u32` tag `∉ {0, 1}` |
| `AnchorDiscriminator` | 8 | First 8 bytes of account or instruction buffer, compared with an 8-byte value the caller supplies | Returns `false` if length `< 8` or prefix differs |
| `BorshVec α maxLen` | `4 + n * elemSize` | 4-byte LE `u32` count `n` followed by `n` encoded elements | Length `< 4`, `n > maxLen`, or element decode failure |

## Theorem index

### `BorshLean.Primitives` (`BorshLean/Primitives.lean`, 14 theorems)

| Theorem | Guarantee |
| --- | --- |
| `u8_len` | `(encodeU8 v).length = 1` |
| `u16_len` | `(encodeU16 v).length = 2` |
| `u32_len` | `(encodeU32 v).length = 4` |
| `u64_len` | `(encodeU64 v).length = 8` |
| `bool_len` | `(encodeBool b).length = 1` |
| `u8_roundtrip` | `decodeU8 (encodeU8 v ++ rest) = some (v, rest)` |
| `u16_roundtrip` | `decodeU16 (encodeU16 v ++ rest) = some (v, rest)` |
| `u32_roundtrip` | `decodeU32 (encodeU32 v ++ rest) = some (v, rest)` |
| `u64_roundtrip` | `decodeU64 (encodeU64 v ++ rest) = some (v, rest)` |
| `bool_roundtrip` | `decodeBool (encodeBool b ++ rest) = some (b, rest)` |
| `bool_rejects_invalid_tag` | `b ≠ 0 → b ≠ 1 → decodeBool (b :: rest) = none` |
| `u16_rejects_short` | `bs.length < 2 → decodeU16 bs = none` |
| `u32_rejects_short` | `bs.length < 4 → decodeU32 bs = none` |
| `u64_rejects_short` | `bs.length < 8 → decodeU64 bs = none` |

### `BorshLean.Solana` (`BorshLean/Solana.lean`, 11 theorems)

| Theorem | Guarantee |
| --- | --- |
| `coption_none_len` | `(encodeCOptionPubkey .none).length = 36` |
| `coption_some_len` | `(encodeCOptionPubkey (.some pk)).length = 36` |
| `coption_roundtrip` | `decodeCOptionPubkey (encodeCOptionPubkey opt ++ rest) = some (opt, rest)` |
| `coption_rejects_bad_tag` | `tag ≠ 0 → tag ≠ 1 → decodeCOptionPubkey (encodeU32 tag ++ tail) = none` |
| `coption_rejects_short` | `bs.length < 36 → decodeCOptionPubkey bs = none` |
| `discriminator_match_sound` | `checkAnchorDiscriminator expected data = true ↔ data.length ≥ 8 ∧ data.take 8 = expected.bytes` |
| `discriminator_match_prefix` | `checkAnchorDiscriminator expected (expected.bytes ++ body) = true` |
| `discriminator_rejects_short` | `data.length < 8 → checkAnchorDiscriminator expected data = false` |
| `borsh_vec_len_exact` | `(encodeBorshVec encElem v).length = 4 + v.items.length * elemSize` for fixed-width elements |
| `borsh_vec_roundtrip` | `decodeBorshVec maxLen decElem (encodeBorshVec encElem v ++ rest) = some (v, rest)` when `maxLen < 2^32` |
| `borsh_vec_rejects_over_bound` | `count.toNat > maxLen → decodeBorshVec maxLen decElem (encodeU32 count ++ payload) = none` |

The discriminator theorems prove a byte-prefix comparison only. `checkAnchorDiscriminator` takes the expected 8 bytes from the caller and never computes `sha256("<namespace>:<name>")`, so no theorem says a given value is the discriminator Anchor derives for an account or instruction name. The Lean library does not contain sha256.

### `BorshLean.Solana.ProgramData` (`BorshLean/Solana/ProgramData.lean`, 5 theorems)

The 45-byte header of an upgradeable-loader ProgramData account: `u32` tag 3, `u64` last-deploy slot, `Option<Pubkey>` (tag 0 or 1, then 32 bytes). After a 0 tag the loader can leave the old key in the 32 bytes; `decode` ignores them.

| Theorem | Guarantee |
| --- | --- |
| `encode_len` | `(encode h).length = 45` |
| `roundtrip` | `decode (encode h ++ rest) = some (h, rest)` |
| `rejects_short` | `bs.length < 45 → decode bs = none` |
| `rejects_bad_tag` | `tag ≠ 3 → decode (encodeU32 tag ++ tail) = none` |
| `rejects_bad_option` | `t > 1 → decode (encodeU32 3 ++ encodeU64 slot ++ t :: tail) = none` |

### `BorshLean.Elf64` (`BorshLean/Elf64.lean`, 6 theorems)

`extent b` is the file length an ELF64 little-endian image implies by its headers: the largest of the 64-byte header, the end of each header table, every `PT_LOAD` `p_offset + p_filesz` and every section `sh_offset + sh_size` except `SHT_NOBITS`. It returns `none` for anything else, for entry sizes too small for their fields, for a table that runs past the input, and for an implied length above the input.

| Theorem | Guarantee |
| --- | --- |
| `extent_le_size` | `extent b = some n → n ≤ b.size` |
| `extent_ge_header` | `extent b = some n → 64 ≤ n` |
| `extent_rejects_non_elf` | `isElf64LE b = false → extent b = none` |
| `extent_rejects_short` | `b.size < 64 → extent b = none` |
| `extent_rejects_elf32` | `b[4]! ≠ 2 → extent b = none` |
| `extent_rejects_big_endian` | `b[5]! ≠ 1 → extent b = none` |

The JS mirrors are `decodeProgramDataHeader` and `elfExtent` in `src/index.mjs`; `lean-solana verify <programId>` uses them. `test/program-data.test.mjs` runs `lake exe borsh-diff` and the JS mirror over real mainnet accounts (`test/fixtures/programdata-corpus.json`, refreshed by `scripts/fetch-corpus.mjs`) and generated malformed inputs, and requires the two outputs to match line for line.

## Usage

### JavaScript (ESM)

The package is not published to npm yet. Until it is, import from `packages/borsh-lean/src/index.mjs` in this repo.

```js
import {
  encodeU16LE,
  decodeU16LE,
  encodeU32LE,
  decodeU32LE,
  encodeU64LE,
  decodeU64LE,
  encodeCOptionPubkey,
  decodeCOptionPubkey,
  checkAnchorDiscriminator,
  BORSH_THEOREMS,
} from "@leansvm/borsh-lean";

const lamportsBytes = encodeU64LE(1_000_000_000n);
const lamports = decodeU64LE(lamportsBytes); // 1000000000n

const authority = new Uint8Array(32).fill(7);
const encodedOpt = encodeCOptionPubkey(authority); // 36 bytes
const decodedOpt = decodeCOptionPubkey(encodedOpt); // 32-byte Uint8Array

const disc = Uint8Array.of(23, 183, 248, 55, 96, 216, 172, 96);
const ok = checkAnchorDiscriminator(accountData, disc);
console.log(BORSH_THEOREMS.length); // 25
```

All primitive decoders and `decodeCOptionPubkey` accept an optional byte `offset` as the second argument and throw `RangeError` on truncated buffers or invalid `COptionPubkey` tags.

### Lean 4 (Lake)

Add `borsh-lean` as a path or git dependency in `lakefile.toml`:

```toml
[[require]]
name = "borsh-lean"
path = "../borsh-lean"
```

Import the root library or individual modules:

```lean
import BorshLean

open BorshLean.Primitives
open BorshLean.Solana

#check u64_roundtrip
#check coption_roundtrip
#check discriminator_match_sound
#check borsh_vec_len_exact
```

## Verification

Build the Lean library from scratch (requires Lean 4 via `elan`):

```bash
lake clean && lake build
```

Run the JavaScript test suite (boundary tests, 50-case deterministic fuzz roundtrips, malformed-input checks, a zero-`sorry`/zero-`axiom` source scan, and a live `lake build` check):

```bash
node --test
```
