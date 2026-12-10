/**
 * @leansvm/borsh-lean
 *
 * Pure ESM (zero external dependencies) little-endian Borsh primitives,
 * SPL Token COption<Pubkey> codec, Anchor 8-byte discriminator checker,
 * upgradeable-loader ProgramData header and ELF64 extent mirrors,
 * and theorem manifest backed by pure Lean 4 core proofs (`BorshLean`).
 */

const MAX_U16 = 0xffff;
const MAX_U32 = 0xffffffff;
const MAX_U64 = 0xffffffffffffffffn;
const PUBKEY_BYTES = 32;
const COPTION_PUBKEY_BYTES = 36;
const DISCRIMINATOR_BYTES = 8;
const PROGRAMDATA_HEADER_BYTES = 45;

function assertUint8Array(value, label) {
  if (!(value instanceof Uint8Array)) {
    throw new TypeError(`${label} must be a Uint8Array`);
  }
}

function assertReadableRange(bytes, offset, needed, label) {
  assertUint8Array(bytes, label);
  if (typeof offset !== "number" || !Number.isInteger(offset) || offset < 0) {
    throw new RangeError(`${label} offset must be a non-negative integer, got ${offset}`);
  }
  if (offset + needed > bytes.length) {
    throw new RangeError(
      `${label} requires ${needed} bytes at offset ${offset}, buffer length is ${bytes.length}`
    );
  }
}

/**
 * Encode an unsigned 16-bit integer as 2 little-endian bytes.
 * @param {number} value
 * @returns {Uint8Array}
 */
export function encodeU16LE(value) {
  if (typeof value !== "number" || !Number.isInteger(value) || value < 0 || value > MAX_U16) {
    throw new RangeError(`encodeU16LE expected integer in [0, ${MAX_U16}], got ${value}`);
  }
  return Uint8Array.of(value & 0xff, (value >>> 8) & 0xff);
}

/**
 * Decode 2 little-endian bytes into an unsigned 16-bit integer.
 * @param {Uint8Array} bytes
 * @param {number} [offset=0]
 * @returns {number}
 */
export function decodeU16LE(bytes, offset = 0) {
  assertReadableRange(bytes, offset, 2, "decodeU16LE");
  return bytes[offset] | (bytes[offset + 1] << 8);
}

/**
 * Encode an unsigned 32-bit integer as 4 little-endian bytes.
 * @param {number} value
 * @returns {Uint8Array}
 */
export function encodeU32LE(value) {
  if (typeof value !== "number" || !Number.isInteger(value) || value < 0 || value > MAX_U32) {
    throw new RangeError(`encodeU32LE expected integer in [0, ${MAX_U32}], got ${value}`);
  }
  return Uint8Array.of(
    value & 0xff,
    (value >>> 8) & 0xff,
    (value >>> 16) & 0xff,
    (value >>> 24) & 0xff
  );
}

/**
 * Decode 4 little-endian bytes into an unsigned 32-bit integer.
 * @param {Uint8Array} bytes
 * @param {number} [offset=0]
 * @returns {number}
 */
export function decodeU32LE(bytes, offset = 0) {
  assertReadableRange(bytes, offset, 4, "decodeU32LE");
  return (
    (bytes[offset] |
      (bytes[offset + 1] << 8) |
      (bytes[offset + 2] << 16) |
      (bytes[offset + 3] << 24)) >>>
    0
  );
}

/**
 * Encode an unsigned 64-bit integer (`bigint` or safe non-negative integer `number`)
 * as 8 little-endian bytes.
 * @param {bigint | number} value
 * @returns {Uint8Array}
 */
export function encodeU64LE(value) {
  let v;
  if (typeof value === "bigint") {
    v = value;
  } else if (typeof value === "number") {
    if (!Number.isSafeInteger(value) || value < 0) {
      throw new RangeError(`encodeU64LE expected non-negative safe integer or bigint, got ${value}`);
    }
    v = BigInt(value);
  } else {
    throw new TypeError(`encodeU64LE expected bigint or number, got ${typeof value}`);
  }

  if (v < 0n || v > MAX_U64) {
    throw new RangeError(`encodeU64LE expected value in [0, ${MAX_U64}], got ${v}`);
  }

  return Uint8Array.of(
    Number(v & 0xffn),
    Number((v >> 8n) & 0xffn),
    Number((v >> 16n) & 0xffn),
    Number((v >> 24n) & 0xffn),
    Number((v >> 32n) & 0xffn),
    Number((v >> 40n) & 0xffn),
    Number((v >> 48n) & 0xffn),
    Number((v >> 56n) & 0xffn)
  );
}

/**
 * Decode 8 little-endian bytes into an unsigned 64-bit `bigint`.
 * @param {Uint8Array} bytes
 * @param {number} [offset=0]
 * @returns {bigint}
 */
export function decodeU64LE(bytes, offset = 0) {
  assertReadableRange(bytes, offset, 8, "decodeU64LE");
  return (
    BigInt(bytes[offset]) |
    (BigInt(bytes[offset + 1]) << 8n) |
    (BigInt(bytes[offset + 2]) << 16n) |
    (BigInt(bytes[offset + 3]) << 24n) |
    (BigInt(bytes[offset + 4]) << 32n) |
    (BigInt(bytes[offset + 5]) << 40n) |
    (BigInt(bytes[offset + 6]) << 48n) |
    (BigInt(bytes[offset + 7]) << 56n)
  );
}

/**
 * Encode an SPL Token `COption<Pubkey>` (36 bytes):
 * - `null` / `undefined` -> `[0, 0, 0, 0]` followed by 32 zero bytes
 * - 32-byte `Uint8Array` -> `[1, 0, 0, 0]` followed by the 32 pubkey bytes
 * @param {Uint8Array | null | undefined} pubkey
 * @returns {Uint8Array}
 */
export function encodeCOptionPubkey(pubkey) {
  const out = new Uint8Array(COPTION_PUBKEY_BYTES);
  if (pubkey === null || pubkey === undefined) {
    return out;
  }
  assertUint8Array(pubkey, "encodeCOptionPubkey pubkey");
  if (pubkey.length !== PUBKEY_BYTES) {
    throw new RangeError(
      `encodeCOptionPubkey expected 32-byte pubkey, got ${pubkey.length} bytes`
    );
  }
  out[0] = 1;
  out.set(pubkey, 4);
  return out;
}

/**
 * Decode an SPL Token `COption<Pubkey>` from 36 bytes starting at `offset`.
 * Returns `null` when tag is `0`, a 32-byte `Uint8Array` when tag is `1`,
 * and throws `RangeError` for truncated buffers or tags other than `0` / `1`.
 * @param {Uint8Array} bytes
 * @param {number} [offset=0]
 * @returns {Uint8Array | null}
 */
export function decodeCOptionPubkey(bytes, offset = 0) {
  assertReadableRange(bytes, offset, COPTION_PUBKEY_BYTES, "decodeCOptionPubkey");
  const tag = decodeU32LE(bytes, offset);
  if (tag === 0) {
    return null;
  }
  if (tag === 1) {
    return bytes.slice(offset + 4, offset + COPTION_PUBKEY_BYTES);
  }
  throw new RangeError(`Invalid COptionPubkey tag: ${tag} (expected 0 or 1)`);
}

/**
 * Return `true` iff `data` has at least 8 bytes and its first 8 bytes equal `expected`.
 * @param {Uint8Array} data
 * @param {Uint8Array | readonly number[]} expected
 * @returns {boolean}
 */
export function checkAnchorDiscriminator(data, expected) {
  assertUint8Array(data, "checkAnchorDiscriminator data");
  let expectedBytes;
  if (expected instanceof Uint8Array) {
    expectedBytes = expected;
  } else if (Array.isArray(expected)) {
    expectedBytes = Uint8Array.from(expected);
  } else {
    throw new TypeError("checkAnchorDiscriminator expected must be a Uint8Array or byte array");
  }
  if (expectedBytes.length !== DISCRIMINATOR_BYTES) {
    throw new RangeError(
      `checkAnchorDiscriminator expected 8-byte discriminator, got ${expectedBytes.length} bytes`
    );
  }
  if (data.length < DISCRIMINATOR_BYTES) {
    return false;
  }
  for (let i = 0; i < DISCRIMINATOR_BYTES; i++) {
    if (data[i] !== expectedBytes[i]) {
      return false;
    }
  }
  return true;
}

/**
 * Mirror of `BorshLean.Solana.ProgramData.decode`: the 45-byte header of an upgradeable-loader
 * ProgramData account (u32 tag 3, u64 slot, Option<Pubkey> with tag 0 or 1). Returns `null`
 * where the Lean decoder returns `none`: under 45 bytes, tag other than 3, option tag above 1.
 * The 32 bytes after a 0 option tag are ignored (the loader leaves the old key there).
 * @param {Uint8Array} bytes
 * @returns {{ slot: bigint, authority: Uint8Array | null } | null}
 */
export function decodeProgramDataHeader(bytes) {
  assertUint8Array(bytes, "decodeProgramDataHeader");
  if (bytes.length < PROGRAMDATA_HEADER_BYTES || decodeU32LE(bytes, 0) !== 3 || bytes[12] > 1) return null;
  return { slot: decodeU64LE(bytes, 4), authority: bytes[12] === 1 ? bytes.slice(13, 45) : null };
}

/**
 * Mirror of `BorshLean.Elf64.extent`: the ELF64 little-endian file length implied by the headers
 * (ELF header, both header tables, every PT_LOAD p_offset + p_filesz, every non-NOBITS section
 * sh_offset + sh_size), or `null` where the Lean function returns `none`. BigInt arithmetic
 * stands in for Lean's unbounded Nat, so huge u64 offsets compare exactly.
 * @param {Uint8Array} bytes
 * @returns {number | null}
 */
export function elfExtent(bytes) {
  assertUint8Array(bytes, "elfExtent");
  const size = BigInt(bytes.length);
  if (bytes.length < 64 || bytes[0] !== 0x7f || bytes[1] !== 0x45 || bytes[2] !== 0x4c || bytes[3] !== 0x46 || bytes[4] !== 2 || bytes[5] !== 1) return null;
  const u16 = (o) => BigInt(bytes[o] | (bytes[o + 1] << 8));
  const u32 = (o) => BigInt(decodeU32LE(bytes, o));
  const u64 = (o) => decodeU64LE(bytes, o);
  const max = (...xs) => xs.reduce((a, b) => (a > b ? a : b));
  const phoff = u64(32), shoff = u64(40), phent = u16(54), phnum = u16(56), shent = u16(58), shnum = u16(60);
  const tableEnd = (off, num, ent) => (num === 0n ? 0n : off + num * ent);
  const phEnd = tableEnd(phoff, phnum, phent);
  const shEnd = tableEnd(shoff, shnum, shent);
  if ((phnum !== 0n && phent < 56n) || (shnum !== 0n && shent < 64n) || phEnd > size || shEnd > size) return null;
  let n = max(64n, phEnd, shEnd);
  // The tables fit in the input, so every read below is in range (Number offsets are exact here).
  for (let i = 0n; i < phnum; i++) {
    const e = Number(phoff + i * phent);
    if (u32(e) === 1n) n = max(n, u64(e + 8) + u64(e + 32));
  }
  for (let i = 0n; i < shnum; i++) {
    const e = Number(shoff + i * shent);
    if (u32(e + 4) !== 8n) n = max(n, u64(e + 24) + u64(e + 32));
  }
  return n <= size ? Number(n) : null;
}

/**
 * Complete catalog of public Lean 4 theorems proven in `BorshLean`.
 */
export const BORSH_THEOREMS = Object.freeze([
  Object.freeze({
    name: "u8_len",
    qualifiedName: "BorshLean.Primitives.u8_len",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "encodeU8 always produces 1 byte.",
  }),
  Object.freeze({
    name: "u16_len",
    qualifiedName: "BorshLean.Primitives.u16_len",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "encodeU16 always produces 2 bytes.",
  }),
  Object.freeze({
    name: "u32_len",
    qualifiedName: "BorshLean.Primitives.u32_len",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "encodeU32 always produces 4 bytes.",
  }),
  Object.freeze({
    name: "u64_len",
    qualifiedName: "BorshLean.Primitives.u64_len",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "encodeU64 always produces 8 bytes.",
  }),
  Object.freeze({
    name: "bool_len",
    qualifiedName: "BorshLean.Primitives.bool_len",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "encodeBool always produces 1 byte.",
  }),
  Object.freeze({
    name: "u8_roundtrip",
    qualifiedName: "BorshLean.Primitives.u8_roundtrip",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "decodeU8 inverts encodeU8 while preserving trailing bytes.",
  }),
  Object.freeze({
    name: "u16_roundtrip",
    qualifiedName: "BorshLean.Primitives.u16_roundtrip",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "decodeU16 inverts little-endian encodeU16 while preserving trailing bytes.",
  }),
  Object.freeze({
    name: "u32_roundtrip",
    qualifiedName: "BorshLean.Primitives.u32_roundtrip",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "decodeU32 inverts little-endian encodeU32 while preserving trailing bytes.",
  }),
  Object.freeze({
    name: "u64_roundtrip",
    qualifiedName: "BorshLean.Primitives.u64_roundtrip",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "decodeU64 inverts little-endian encodeU64 while preserving trailing bytes.",
  }),
  Object.freeze({
    name: "bool_roundtrip",
    qualifiedName: "BorshLean.Primitives.bool_roundtrip",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "decodeBool inverts encodeBool while preserving trailing bytes.",
  }),
  Object.freeze({
    name: "bool_rejects_invalid_tag",
    qualifiedName: "BorshLean.Primitives.bool_rejects_invalid_tag",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "decodeBool returns none for every byte other than 0 or 1.",
  }),
  Object.freeze({
    name: "u16_rejects_short",
    qualifiedName: "BorshLean.Primitives.u16_rejects_short",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "decodeU16 returns none on buffers shorter than 2 bytes.",
  }),
  Object.freeze({
    name: "u32_rejects_short",
    qualifiedName: "BorshLean.Primitives.u32_rejects_short",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "decodeU32 returns none on buffers shorter than 4 bytes.",
  }),
  Object.freeze({
    name: "u64_rejects_short",
    qualifiedName: "BorshLean.Primitives.u64_rejects_short",
    module: "BorshLean.Primitives",
    file: "BorshLean/Primitives.lean",
    summary: "decodeU64 returns none on buffers shorter than 8 bytes.",
  }),
  Object.freeze({
    name: "coption_none_len",
    qualifiedName: "BorshLean.Solana.coption_none_len",
    module: "BorshLean.Solana",
    file: "BorshLean/Solana.lean",
    summary: "encodeCOptionPubkey .none produces 36 bytes.",
  }),
  Object.freeze({
    name: "coption_some_len",
    qualifiedName: "BorshLean.Solana.coption_some_len",
    module: "BorshLean.Solana",
    file: "BorshLean/Solana.lean",
    summary: "encodeCOptionPubkey (.some pk) produces 36 bytes.",
  }),
  Object.freeze({
    name: "coption_roundtrip",
    qualifiedName: "BorshLean.Solana.coption_roundtrip",
    module: "BorshLean.Solana",
    file: "BorshLean/Solana.lean",
    summary: "decodeCOptionPubkey inverts encodeCOptionPubkey while preserving trailing bytes.",
  }),
  Object.freeze({
    name: "coption_rejects_bad_tag",
    qualifiedName: "BorshLean.Solana.coption_rejects_bad_tag",
    module: "BorshLean.Solana",
    file: "BorshLean/Solana.lean",
    summary: "decodeCOptionPubkey rejects every u32 tag other than 0 or 1.",
  }),
  Object.freeze({
    name: "coption_rejects_short",
    qualifiedName: "BorshLean.Solana.coption_rejects_short",
    module: "BorshLean.Solana",
    file: "BorshLean/Solana.lean",
    summary: "decodeCOptionPubkey returns none on buffers shorter than 36 bytes.",
  }),
  Object.freeze({
    name: "discriminator_match_sound",
    qualifiedName: "BorshLean.Solana.discriminator_match_sound",
    module: "BorshLean.Solana",
    file: "BorshLean/Solana.lean",
    summary: "checkAnchorDiscriminator returns true iff data has >= 8 bytes and its 8-byte prefix equals expected.",
  }),
  Object.freeze({
    name: "discriminator_match_prefix",
    qualifiedName: "BorshLean.Solana.discriminator_match_prefix",
    module: "BorshLean.Solana",
    file: "BorshLean/Solana.lean",
    summary: "checkAnchorDiscriminator accepts any buffer prefixed with expected.bytes.",
  }),
  Object.freeze({
    name: "discriminator_rejects_short",
    qualifiedName: "BorshLean.Solana.discriminator_rejects_short",
    module: "BorshLean.Solana",
    file: "BorshLean/Solana.lean",
    summary: "checkAnchorDiscriminator returns false on buffers shorter than 8 bytes.",
  }),
  Object.freeze({
    name: "borsh_vec_len_exact",
    qualifiedName: "BorshLean.Solana.borsh_vec_len_exact",
    module: "BorshLean.Solana",
    file: "BorshLean/Solana.lean",
    summary: "encodeBorshVec over fixed-size elements has exact length 4 + items.length * elemSize.",
  }),
  Object.freeze({
    name: "borsh_vec_roundtrip",
    qualifiedName: "BorshLean.Solana.borsh_vec_roundtrip",
    module: "BorshLean.Solana",
    file: "BorshLean/Solana.lean",
    summary: "decodeBorshVec inverts encodeBorshVec when maxLen < 2^32 and element codec roundtrips.",
  }),
  Object.freeze({
    name: "borsh_vec_rejects_over_bound",
    qualifiedName: "BorshLean.Solana.borsh_vec_rejects_over_bound",
    module: "BorshLean.Solana",
    file: "BorshLean/Solana.lean",
    summary: "decodeBorshVec returns none whenever the encoded u32 length prefix exceeds maxLen.",
  }),
  Object.freeze({
    name: "encode_len",
    qualifiedName: "BorshLean.Solana.ProgramData.encode_len",
    module: "BorshLean.Solana.ProgramData",
    file: "BorshLean/Solana/ProgramData.lean",
    summary: "ProgramData.encode always produces the 45-byte header.",
  }),
  Object.freeze({
    name: "roundtrip",
    qualifiedName: "BorshLean.Solana.ProgramData.roundtrip",
    module: "BorshLean.Solana.ProgramData",
    file: "BorshLean/Solana/ProgramData.lean",
    summary: "ProgramData.decode inverts encode while preserving the bytes after the header.",
  }),
  Object.freeze({
    name: "rejects_short",
    qualifiedName: "BorshLean.Solana.ProgramData.rejects_short",
    module: "BorshLean.Solana.ProgramData",
    file: "BorshLean/Solana/ProgramData.lean",
    summary: "ProgramData.decode returns none on inputs shorter than 45 bytes.",
  }),
  Object.freeze({
    name: "rejects_bad_tag",
    qualifiedName: "BorshLean.Solana.ProgramData.rejects_bad_tag",
    module: "BorshLean.Solana.ProgramData",
    file: "BorshLean/Solana/ProgramData.lean",
    summary: "ProgramData.decode returns none for every u32 tag other than 3.",
  }),
  Object.freeze({
    name: "rejects_bad_option",
    qualifiedName: "BorshLean.Solana.ProgramData.rejects_bad_option",
    module: "BorshLean.Solana.ProgramData",
    file: "BorshLean/Solana/ProgramData.lean",
    summary: "ProgramData.decode returns none for every option tag above 1.",
  }),
  Object.freeze({
    name: "decode_frozen_ignores_key",
    qualifiedName: "BorshLean.Solana.ProgramData.decode_frozen_ignores_key",
    module: "BorshLean.Solana.ProgramData",
    file: "BorshLean/Solana/ProgramData.lean",
    summary: "After a 0 option tag ProgramData.decode ignores the 32 stale key bytes and returns authority none.",
  }),
  Object.freeze({
    name: "decode_eq_take",
    qualifiedName: "BorshLean.Solana.ProgramData.decode_eq_take",
    module: "BorshLean.Solana.ProgramData",
    file: "BorshLean/Solana/ProgramData.lean",
    summary: "ProgramData.decode reads only the first 45 bytes and returns every later byte as the rest.",
  }),
  Object.freeze({
    name: "decode_rest_eq_drop",
    qualifiedName: "BorshLean.Solana.ProgramData.decode_rest_eq_drop",
    module: "BorshLean.Solana.ProgramData",
    file: "BorshLean/Solana/ProgramData.lean",
    summary: "Whenever ProgramData.decode succeeds, the rest it returns is the input after byte 45.",
  }),
  Object.freeze({
    name: "decode_header_only",
    qualifiedName: "BorshLean.Solana.ProgramData.decode_header_only",
    module: "BorshLean.Solana.ProgramData",
    file: "BorshLean/Solana/ProgramData.lean",
    summary: "Inputs that agree on their first 45 bytes decode to the same header or are both rejected.",
  }),
  Object.freeze({
    name: "extent_le_size",
    qualifiedName: "BorshLean.Elf64.extent_le_size",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent never returns a length larger than the input.",
  }),
  Object.freeze({
    name: "extent_ge_header",
    qualifiedName: "BorshLean.Elf64.extent_ge_header",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent always covers at least the 64-byte ELF header.",
  }),
  Object.freeze({
    name: "extent_rejects_non_elf",
    qualifiedName: "BorshLean.Elf64.extent_rejects_non_elf",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns none for anything that is not ELF64 little-endian.",
  }),
  Object.freeze({
    name: "extent_rejects_short",
    qualifiedName: "BorshLean.Elf64.extent_rejects_short",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns none on inputs shorter than 64 bytes.",
  }),
  Object.freeze({
    name: "extent_rejects_elf32",
    qualifiedName: "BorshLean.Elf64.extent_rejects_elf32",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns none when the class byte is not 2 (64-bit).",
  }),
  Object.freeze({
    name: "extent_rejects_big_endian",
    qualifiedName: "BorshLean.Elf64.extent_rejects_big_endian",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns none when the data byte is not 1 (little-endian).",
  }),
  Object.freeze({
    name: "impliedEnd_covers",
    qualifiedName: "BorshLean.Elf64.impliedEnd_covers",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.impliedEnd covers the ELF header, both header tables, every PT_LOAD end and every non-NOBITS section end.",
  }),
  Object.freeze({
    name: "impliedEnd_least",
    qualifiedName: "BorshLean.Elf64.impliedEnd_least",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.impliedEnd is the least number that covers all of them.",
  }),
  Object.freeze({
    name: "extent_eq_some_iff",
    qualifiedName: "BorshLean.Elf64.extent_eq_some_iff",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns n exactly when the header checks pass, n is impliedEnd and n fits in the input.",
  }),
  Object.freeze({
    name: "extent_spec",
    qualifiedName: "BorshLean.Elf64.extent_spec",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns n exactly when the header checks pass, n is the maximum of every end the headers name, and n fits in the input.",
  }),
  Object.freeze({
    name: "extent_eq_none_iff",
    qualifiedName: "BorshLean.Elf64.extent_eq_none_iff",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns none exactly when a header check fails or the input is shorter than impliedEnd.",
  }),
  Object.freeze({
    name: "extent_rejects_table_past_input",
    qualifiedName: "BorshLean.Elf64.extent_rejects_table_past_input",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns none when either header table runs past the input.",
  }),
  Object.freeze({
    name: "extent_rejects_segment_past_input",
    qualifiedName: "BorshLean.Elf64.extent_rejects_segment_past_input",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns none when a PT_LOAD p_offset + p_filesz runs past the input.",
  }),
  Object.freeze({
    name: "extent_rejects_section_past_input",
    qualifiedName: "BorshLean.Elf64.extent_rejects_section_past_input",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns none when a section sh_offset + sh_size runs past the input.",
  }),
  Object.freeze({
    name: "extent_rejects_wrapping_segment",
    qualifiedName: "BorshLean.Elf64.extent_rejects_wrapping_segment",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns none when a PT_LOAD end reaches 2^64, for any input under 2^64 bytes.",
  }),
  Object.freeze({
    name: "extent_rejects_wrapping_section",
    qualifiedName: "BorshLean.Elf64.extent_rejects_wrapping_section",
    module: "BorshLean.Elf64",
    file: "BorshLean/Elf64.lean",
    summary: "Elf64.extent returns none when a section end reaches 2^64, for any input under 2^64 bytes.",
  }),
]);
