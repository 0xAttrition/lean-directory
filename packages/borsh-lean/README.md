# `@leansvm/borsh-lean`

Lean 4 verified little-endian Borsh codecs and Solana wire-format decoders paired with a zero-dependency JavaScript ESM runtime.

The Lean library compiles against pure Lean 4 core (`leanprover/lean4:v4.36.0`) with no Mathlib dependency, no `sorry`, no custom `axiom`, and 50 proven public theorems across `BorshLean.Primitives`, `BorshLean.Solana`, `BorshLean.Solana.ProgramData` and `BorshLean.Elf64`.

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

### `BorshLean.Solana.ProgramData` (`BorshLean/Solana/ProgramData.lean`, 9 theorems)

The 45-byte header of an upgradeable-loader ProgramData account: `u32` tag 3, `u64` last-deploy slot, `Option<Pubkey>` (tag 0 or 1, then 32 bytes). After a 0 tag the loader can leave the old key in the 32 bytes; `decode` ignores them.

| Theorem | Guarantee |
| --- | --- |
| `encode_len` | `(encode h).length = 45` |
| `roundtrip` | `decode (encode h ++ rest) = some (h, rest)` |
| `rejects_short` | `bs.length < 45 → decode bs = none` |
| `rejects_bad_tag` | `tag ≠ 3 → decode (encodeU32 tag ++ tail) = none` |
| `rejects_bad_option` | `t > 1 → decode (encodeU32 3 ++ encodeU64 slot ++ t :: tail) = none` |
| `decode_frozen_ignores_key` | `key.length = 32 → decode (encodeU32 3 ++ encodeU64 slot ++ 0 :: key ++ rest) = some (⟨slot, none⟩, rest)` |
| `decode_eq_take` | `45 ≤ bs.length → decode bs = (decode (bs.take 45)).map (fun p => (p.1, bs.drop 45))` |
| `decode_rest_eq_drop` | `decode bs = some (h, r) → r = bs.drop 45` |
| `decode_header_only` | `bs.take 45 = bs'.take 45 → (decode bs).map Prod.fst = (decode bs').map Prod.fst` |

`roundtrip` says `decode` is a left inverse of `encode` for every header and any trailing bytes. `decode_frozen_ignores_key` covers the removed-authority case for any 32 stale key bytes, not only the zeros `encode` writes. `decode_eq_take`, `decode_rest_eq_drop` and `decode_header_only` say the decoded header depends on the first 45 bytes and nothing else.

### `BorshLean.Elf64` (`BorshLean/Elf64.lean`, 16 theorems)

`extent b` is the file length an ELF64 little-endian image implies by its headers. The definitions it is stated in:

- `HeaderOk b`: the input is at least 64 bytes with the `ELF` magic, class 2 and data 1; `e_phentsize ≥ 56` when `e_phnum ≠ 0`; `e_shentsize ≥ 64` when `e_shnum ≠ 0`; and both header tables (`e_phoff + e_phnum * e_phentsize`, `e_shoff + e_shnum * e_shentsize`, 0 for an empty table) end inside the input.
- `segEnd b i`: `p_offset + p_filesz` of program header `i` when it is `PT_LOAD`, else 0. `secEnd b i`: `sh_offset + sh_size` of section header `i`, or 0 for `SHT_NOBITS`.
- `Covers b m`: `m` is at least 64, both table ends, every `segEnd b i` for `i < e_phnum` and every `secEnd b i` for `i < e_shnum`.
- `impliedEnd b`: the maximum of all of those.

All arithmetic is on unbounded `Nat`, so a sum of two `u64` fields at or above `2^64` is compared in full and never wraps. The JS mirror uses `BigInt` for the same reason.

| Theorem | Guarantee |
| --- | --- |
| `extent_spec` | `extent b = some n ↔ HeaderOk b ∧ Covers b n ∧ (∀ m, Covers b m → n ≤ m) ∧ n ≤ b.size` |
| `extent_eq_some_iff` | `extent b = some n ↔ HeaderOk b ∧ n = impliedEnd b ∧ n ≤ b.size` |
| `extent_eq_none_iff` | `extent b = none ↔ ¬ HeaderOk b ∨ b.size < impliedEnd b` |
| `impliedEnd_covers` | `Covers b (impliedEnd b)` |
| `impliedEnd_least` | `Covers b m → impliedEnd b ≤ m` |
| `extent_rejects_table_past_input` | `b.size < phEnd b ∨ b.size < shEnd b → extent b = none` |
| `extent_rejects_segment_past_input` | `i < phnum b → b.size < segEnd b i → extent b = none` |
| `extent_rejects_section_past_input` | `i < shnum b → b.size < secEnd b i → extent b = none` |
| `extent_rejects_wrapping_segment` | `b.size < 2^64 → i < phnum b → 2^64 ≤ segEnd b i → extent b = none` |
| `extent_rejects_wrapping_section` | `b.size < 2^64 → i < shnum b → 2^64 ≤ secEnd b i → extent b = none` |
| `extent_le_size` | `extent b = some n → n ≤ b.size` |
| `extent_ge_header` | `extent b = some n → 64 ≤ n` |
| `extent_rejects_non_elf` | `isElf64LE b = false → extent b = none` |
| `extent_rejects_short` | `b.size < 64 → extent b = none` |
| `extent_rejects_elf32` | `b[4]! ≠ 2 → extent b = none` |
| `extent_rejects_big_endian` | `b[5]! ≠ 1 → extent b = none` |

`extent_spec` is the full statement of what `extent` computes: the least length that covers the ELF header, both header tables, every `PT_LOAD` segment's file bytes and every section with file bytes, returned only when the header checks pass and the input holds that many bytes. It says nothing about whether those segments hold a well-formed or loadable program.

### What is proved and what is only tested

Proved in Lean, with no `sorry` and no custom axiom: everything in the tables above, about the Lean functions `ProgramData.decode`, `ProgramData.encode` and `Elf64.extent`. `#print axioms` on all 50 theorems shows only `propext`, `Quot.sound` and `Classical.choice` (six theorems use none); `test/program-data.test.mjs` checks this on every run.

Only tested: that the JS functions `decodeProgramDataHeader` and `elfExtent` in `src/index.mjs`, which `lean-solana verify` calls, compute the same thing as the Lean functions. Nothing proves the JS equal to the Lean. The differential tests compile `BorshDiff.lean` to the `borsh-diff` executable and require its output to match the JS mirror line for line on every account in `test/fixtures/programdata-corpus.json` (128 mainnet programs: 124 on the upgradeable loader and 4 on BPFLoader2), on hand-made malformed inputs, and on 12,000 seeded synthetic headers with zero counts, undersized entries, offsets at and near `2^64`, truncated tables, wrong magic, class or data bytes, and random ProgramData tags and option bytes. The compiled executable is itself only as trustworthy as the Lean compiler and runtime. Also untested by proof: that the loader's real account layout matches this model of it; the corpus is the evidence for that.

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
console.log(BORSH_THEOREMS.length); // 50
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
