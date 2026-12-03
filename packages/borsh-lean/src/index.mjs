/**
 * @leansvm/borsh-lean
 *
 * Pure ESM (zero external dependencies) little-endian Borsh primitives,
 * SPL Token COption<Pubkey> codec, Anchor 8-byte discriminator checker,
 * and theorem manifest backed by pure Lean 4 core proofs (`BorshLean`).
 */

const MAX_U16 = 0xffff;
const MAX_U32 = 0xffffffff;
const MAX_U64 = 0xffffffffffffffffn;
const PUBKEY_BYTES = 32;
const COPTION_PUBKEY_BYTES = 36;
const DISCRIMINATOR_BYTES = 8;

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
]);
