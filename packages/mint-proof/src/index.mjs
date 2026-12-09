/**
 * @leansvm/mint-proof
 *
 * Pure ESM (Node 24 + Cloudflare Workers, zero external dependencies) decoder,
 * live Solana RPC inspector, and standalone Lean 4 proof generator for
 * SPL Token / Token-2022 Mint accounts and pump.fun SharingConfig accounts.
 */

import { findProgramAddress } from './pda.mjs';

export { findProgramAddress, isOnCurve, createProgramAddress } from './pda.mjs';

export const DEFAULT_RPC_URL = 'https://api.mainnet-beta.solana.com';
export const SPL_TOKEN_PROGRAM_ID = 'TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA';
export const TOKEN_2022_PROGRAM_ID = 'TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb';
export const SPL_MINT_MIN_SIZE = 82;
export const FEE_SHARING_HEADER_SIZE = 80;
export const SHAREHOLDER_ENTRY_SIZE = 34;
export const MAX_SHAREHOLDERS = 10;
export const BPS_DENOMINATOR = 10000;
export const FEE_SHARING_DISCRIMINATOR = Object.freeze([216, 74, 9, 0, 56, 140, 93, 75]);

export const BONDING_CURVE_MIN_SIZE = 81;
export const BONDING_CURVE_DISCRIMINATOR = Object.freeze([23, 183, 248, 55, 96, 216, 172, 96]);

export const TOKEN_2022_ACCOUNT_TYPE_OFFSET = 165;
export const TOKEN_2022_TLV_START_OFFSET = 166;
export const TOKEN_2022_ACCOUNT_TYPE_MINT = 1;

/** pump.fun fees program (owner of SharingConfig accounts), from pump-fun/pump-public-docs idl/pump_fees.json. */
export const PUMP_FEE_PROGRAM_ID = 'pfeeUxB6jkeY1Hxd7CsFCAjcbHA9rWtchMGdZ6VojVZ';
/** SharingConfig PDA seed prefix; seeds are ["sharing-config", mint] (IDL + 3 live accounts, PROBES-MINT.md). */
export const SHARING_CONFIG_SEED = 'sharing-config';
/** Seeds were confirmed against live mainnet accounts on 3 Dec 2026. */
export const SHARING_CONFIG_PDA_VERIFIED = true;

/** Highest assigned Token-2022 ExtensionType tag (PermissionedBurn = 28). Mirrors `extMaxKnownTag`. */
export const TOKEN_2022_MAX_KNOWN_EXTENSION = 28;

/** Mirrors `isDangerousExtensionType` in MintProof/Extensions.lean. */
export const TOKEN_2022_DANGEROUS_EXTENSIONS = Object.freeze({
  1: Object.freeze({
    type: 1,
    name: 'TransferFeeConfig',
    label: 'Transfer Fee',
    severity: 'high',
    reason: 'Protocol-level transfer fee can tax every token transfer'
  }),
  3: Object.freeze({
    type: 3,
    name: 'MintCloseAuthority',
    label: 'Mint Close Authority',
    severity: 'warning',
    reason: 'Close authority can close the mint at zero supply and re-create it at the same address'
  }),
  6: Object.freeze({
    type: 6,
    name: 'DefaultAccountState',
    label: 'Default Account State',
    severity: 'high',
    reason: 'New holder accounts can initialize frozen and block transfers'
  }),
  9: Object.freeze({
    type: 9,
    name: 'NonTransferable',
    label: 'Non-Transferable',
    severity: 'high',
    reason: 'Holders cannot transfer the token'
  }),
  12: Object.freeze({
    type: 12,
    name: 'PermanentDelegate',
    label: 'Permanent Delegate',
    severity: 'critical',
    reason: 'Permanent delegate can transfer or burn tokens from any holder account'
  }),
  14: Object.freeze({
    type: 14,
    name: 'TransferHook',
    label: 'Transfer Hook',
    severity: 'high',
    reason: 'External program runs on every transfer and can revert or censor moves'
  }),
  26: Object.freeze({
    type: 26,
    name: 'Pausable',
    label: 'Pausable',
    severity: 'high',
    reason: 'Pause authority can halt all transfers, mints and burns'
  })
});

/** Token-2022 `ExtensionType` tags 0..28 (solana-program/token-2022 interface/src/extension/mod.rs). */
export const TOKEN_2022_EXTENSION_NAMES = Object.freeze({
  0: 'Uninitialized',
  1: 'TransferFeeConfig',
  2: 'TransferFeeAmount',
  3: 'MintCloseAuthority',
  4: 'ConfidentialTransferMint',
  5: 'ConfidentialTransferAccount',
  6: 'DefaultAccountState',
  7: 'ImmutableOwner',
  8: 'MemoTransfer',
  9: 'NonTransferable',
  10: 'InterestBearingConfig',
  11: 'CpiGuard',
  12: 'PermanentDelegate',
  13: 'NonTransferableAccount',
  14: 'TransferHook',
  15: 'TransferHookAccount',
  16: 'ConfidentialTransferFeeConfig',
  17: 'ConfidentialTransferFeeAmount',
  18: 'MetadataPointer',
  19: 'TokenMetadata',
  20: 'GroupPointer',
  21: 'TokenGroup',
  22: 'GroupMemberPointer',
  23: 'TokenGroupMember',
  24: 'ConfidentialMintBurn',
  25: 'ScaledUiAmount',
  26: 'Pausable',
  27: 'PausableAccount',
  28: 'PermissionedBurn'
});

/** Mirrors `isKnownExtensionType`: assigned, non-sentinel tags 1..28. Tag 35 is an instruction, not an extension. */
export function isKnownExtensionType(type) {
  return Number.isInteger(type) && type >= 1 && type <= TOKEN_2022_MAX_KNOWN_EXTENSION;
}

/** Typed error carrying a stable `code` and the HTTP status an API should map it to. */
export class MintProofError extends Error {
  constructor(code, message, httpStatus) {
    super(message);
    this.name = 'MintProofError';
    this.code = code;
    this.httpStatus = httpStatus;
  }
}

const BASE58_ALPHABET = '123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz';
const BASE58_MAP = new Int16Array(128).fill(-1);
for (let i = 0; i < BASE58_ALPHABET.length; i++) {
  BASE58_MAP[BASE58_ALPHABET.charCodeAt(i)] = i;
}

/**
 * Verified Solana mainnet mint presets with real mainnet account bytes
 * captured at slot 476762248, used ONLY as an explicit offline fallback
 * (`source: 'cached-snapshot'`) when live RPC is unreachable.
 */
export const PRESET_MINTS = Object.freeze({
  EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v: Object.freeze({
    symbol: 'USDC',
    name: 'USD Coin',
    mint: 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v',
    programId: SPL_TOKEN_PROGRAM_ID,
    slot: 476762248,
    dataBase64:
      'AQAAAJj+huiNm+Lqi8HMpIeLKYjCQPUrhCS/tA7Rot3LXhmbHTWKiLvbHAAGAQEAAABicKqKWcWUBbRShshncubNEm6bil06OFNtN/e0FOi2Zw=='
  }),
  DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263: Object.freeze({
    symbol: 'BONK',
    name: 'Bonk',
    mint: 'DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263',
    programId: SPL_TOKEN_PROGRAM_ID,
    slot: 476762248,
    dataBase64:
      'AAAAAHlZUWfaSAxa4TRFAdIRt3NjQOP73wDs3mO2TciKzC8cOsHUBq7XHXoFAQAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAAA=='
  }),
  JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN: Object.freeze({
    symbol: 'JUP',
    name: 'Jupiter',
    mint: 'JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN',
    programId: SPL_TOKEN_PROGRAM_ID,
    slot: 476762248,
    dataBase64:
      'AAAAAAR52GkzETukAZvPEQhyTvOJYJx7N+gEvMOLMHR3hqi8Uw3qD3xgGAAGAQAAAAAEedhpMxE7pAGbzxEIck7ziWCcezfoBLzDizB0d4aovA=='
  }),
  EKpQGSJtjMFqKZ9KQanSqYXRcF8fBopzLHYxdM65zcjm: Object.freeze({
    symbol: 'WIF',
    name: 'dogwifhat',
    mint: 'EKpQGSJtjMFqKZ9KQanSqYXRcF8fBopzLHYxdM65zcjm',
    programId: SPL_TOKEN_PROGRAM_ID,
    slot: 476762248,
    dataBase64:
      'AAAAAA4EesA+DPAMJ/KLCHOzM3gAvuvhNFFzXHWwlBt0+H3qBzvksG+MAwAGAQAAAAAOBHrAPgzwDCfyiwhzszN4AL7r4TRRc1x1sJQbdPh96g=='
  })
});

/** Encode raw bytes as lowercase hex. */
export function bytesToHex(bytes) {
  let out = '';
  for (let i = 0; i < bytes.length; i++) {
    out += bytes[i].toString(16).padStart(2, '0');
  }
  return out;
}

/** Decode a hex string into a Uint8Array. */
export function hexToBytes(hex) {
  const clean = hex.startsWith('0x') ? hex.slice(2) : hex;
  if (clean.length % 2 !== 0 || !/^[0-9a-fA-F]*$/.test(clean)) {
    throw new Error('Invalid hex string');
  }
  const out = new Uint8Array(clean.length / 2);
  for (let i = 0; i < out.length; i++) {
    out[i] = parseInt(clean.slice(i * 2, i * 2 + 2), 16);
  }
  return out;
}

/** Decode a Base64 string into a Uint8Array (Node 24 + Cloudflare Worker compatible). */
export function decodeBase64(b64) {
  if (typeof b64 !== 'string') {
    throw new Error('Expected base64 string');
  }
  const binary = atob(b64);
  const bytes = new Uint8Array(binary.length);
  for (let i = 0; i < binary.length; i++) {
    bytes[i] = binary.charCodeAt(i);
  }
  return bytes;
}

/** Encode a Uint8Array as Base64. */
export function encodeBase64(bytes) {
  let binary = '';
  for (let i = 0; i < bytes.length; i++) {
    binary += String.fromCharCode(bytes[i]);
  }
  return btoa(binary);
}

/** Decode a Base58 string into a Uint8Array. */
export function decodeBase58(input) {
  if (typeof input !== 'string' || input.length === 0) {
    throw new Error('Base58 input must be a non-empty string');
  }

  let leadingZeros = 0;
  while (leadingZeros < input.length && input[leadingZeros] === '1') {
    leadingZeros++;
  }

  const size = Math.ceil((input.length * 733) / 1000) + 1;
  const b256 = new Uint8Array(size);

  for (let i = leadingZeros; i < input.length; i++) {
    const code = input.charCodeAt(i);
    const val = code < 128 ? BASE58_MAP[code] : -1;
    if (val === -1) {
      throw new Error(`Invalid Base58 character '${input[i]}' at index ${i}`);
    }
    let carry = val;
    for (let j = size - 1; j >= 0; j--) {
      carry += 58 * b256[j];
      b256[j] = carry & 0xff;
      carry >>>= 8;
    }
  }

  let firstNonZero = 0;
  while (firstNonZero < size && b256[firstNonZero] === 0) {
    firstNonZero++;
  }

  const out = new Uint8Array(leadingZeros + (size - firstNonZero));
  out.set(b256.subarray(firstNonZero), leadingZeros);
  return out;
}

/** Encode a Uint8Array into a Base58 string. */
export function encodeBase58(bytes) {
  const input = bytes instanceof Uint8Array ? bytes : new Uint8Array(bytes);
  if (input.length === 0) {
    return '';
  }

  let leadingZeros = 0;
  while (leadingZeros < input.length && input[leadingZeros] === 0) {
    leadingZeros++;
  }

  const size = Math.ceil((input.length * 138) / 100) + 1;
  const b58 = new Uint8Array(size);

  for (let i = leadingZeros; i < input.length; i++) {
    let carry = input[i];
    for (let j = size - 1; j >= 0; j--) {
      carry += 256 * b58[j];
      b58[j] = carry % 58;
      carry = Math.floor(carry / 58);
    }
  }

  let firstNonZero = 0;
  while (firstNonZero < size && b58[firstNonZero] === 0) {
    firstNonZero++;
  }

  let result = '1'.repeat(leadingZeros);
  for (let i = firstNonZero; i < size; i++) {
    result += BASE58_ALPHABET[b58[i]];
  }
  return result;
}

/** Check whether a string is a valid 32-byte Base58 Solana public key. */
export function isValidSolanaAddress(address) {
  try {
    return decodeBase58(address).length === 32;
  } catch {
    return false;
  }
}

function toUint8Array(input) {
  if (input instanceof Uint8Array) {
    return input;
  }
  if (ArrayBuffer.isView(input)) {
    return new Uint8Array(input.buffer, input.byteOffset, input.byteLength);
  }
  if (input instanceof ArrayBuffer) {
    return new Uint8Array(input);
  }
  if (Array.isArray(input)) {
    return Uint8Array.from(input);
  }
  throw new TypeError('Expected Uint8Array, ArrayBuffer, or byte array');
}

/**
 * Decode an SPL Token / Token-2022 Mint account (base 82-byte layout).
 *
 * Byte offsets:
 * - 0..3:   mintAuthorityOption (u32 LE; 0 = None, 1 = Some)
 * - 4..35:  mintAuthority (32B)
 * - 36..43: supply (u64 LE)
 * - 44:     decimals (u8)
 * - 45:     isInitialized (u8; 0 = false, 1 = true)
 * - 46..49: freezeAuthorityOption (u32 LE; 0 = None, 1 = Some)
 * - 50..81: freezeAuthority (32B)
 */
export function decodeMintAccount(input) {
  const bytes = toUint8Array(input);
  if (bytes.length < SPL_MINT_MIN_SIZE) {
    throw new Error(
      `Mint account must be at least ${SPL_MINT_MIN_SIZE} bytes (got ${bytes.length})`
    );
  }
  // SPL Token mints are exactly 82 bytes; a longer account is a Token-2022 mint only when byte 165 says Mint.
  if (
    bytes.length !== SPL_MINT_MIN_SIZE &&
    !(bytes.length > TOKEN_2022_ACCOUNT_TYPE_OFFSET && bytes[TOKEN_2022_ACCOUNT_TYPE_OFFSET] === TOKEN_2022_ACCOUNT_TYPE_MINT)
  ) {
    throw new Error(`Account of ${bytes.length} bytes is not a mint: expected 82 bytes or AccountType Mint at byte 165`);
  }

  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const mintAuthorityOption = view.getUint32(0, true);
  if (mintAuthorityOption !== 0 && mintAuthorityOption !== 1) {
    throw new Error(`Invalid mintAuthorityOption tag ${mintAuthorityOption} at offset 0 (expected 0 or 1)`);
  }

  const mintAuthorityBytes = bytes.subarray(4, 36);
  const supplyBigInt = view.getBigUint64(36, true);
  const decimals = bytes[44];
  const isInitializedByte = bytes[45];
  if (isInitializedByte !== 0 && isInitializedByte !== 1) {
    throw new Error(`Invalid isInitialized byte ${isInitializedByte} at offset 45 (expected 0 or 1)`);
  }

  const freezeAuthorityOption = view.getUint32(46, true);
  if (freezeAuthorityOption !== 0 && freezeAuthorityOption !== 1) {
    throw new Error(`Invalid freezeAuthorityOption tag ${freezeAuthorityOption} at offset 46 (expected 0 or 1)`);
  }

  const freezeAuthorityBytes = bytes.subarray(50, 82);

  return {
    initialized: isInitializedByte === 1,
    mintAuthorityOption,
    mintAuthorityHex: bytesToHex(mintAuthorityBytes),
    mintAuthorityBase58: mintAuthorityOption === 1 ? encodeBase58(mintAuthorityBytes) : null,
    supply: supplyBigInt.toString(),
    decimals,
    freezeAuthorityOption,
    freezeAuthorityHex: bytesToHex(freezeAuthorityBytes),
    freezeAuthorityBase58: freezeAuthorityOption === 1 ? encodeBase58(freezeAuthorityBytes) : null,
    mintRevoked: mintAuthorityOption === 0,
    freezeRevoked: freezeAuthorityOption === 0,
    byteLength: bytes.length
  };
}

/**
 * Decode a pump.fun `SharingConfig` account.
 *
 * Byte offsets (pump-fun/pump-public-docs idl/pump_fees.json):
 * - 0..7:   discriminator [216, 74, 9, 0, 56, 140, 93, 75]
 * - 8:      bump (u8)
 * - 9:      version (u8)
 * - 10:     status (ConfigStatus: 0 = Paused, 1 = Active)
 * - 11..42: mint (32B)
 * - 43..74: admin (32B)
 * - 75:     adminRevoked (u8)
 * - 76..79: shareholderCount (u32 LE)
 * - 80..:   shareholderCount entries of 34B (32B pubkey + u16 LE bps)
 */
export function decodeFeeSharingConfig(input) {
  const bytes = toUint8Array(input);
  if (bytes.length < FEE_SHARING_HEADER_SIZE) {
    throw new Error(
      `SharingConfig account must be at least ${FEE_SHARING_HEADER_SIZE} bytes (got ${bytes.length})`
    );
  }

  for (let i = 0; i < FEE_SHARING_DISCRIMINATOR.length; i++) {
    if (bytes[i] !== FEE_SHARING_DISCRIMINATOR[i]) {
      throw new Error(
        `Invalid SharingConfig discriminator at byte ${i}: expected ${FEE_SHARING_DISCRIMINATOR[i]}, got ${bytes[i]}`
      );
    }
  }

  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  if (bytes[10] > 1) {
    throw new Error(`Invalid SharingConfig status byte ${bytes[10]} at offset 10 (expected 0 = Paused or 1 = Active)`);
  }
  const active = bytes[10] === 1;
  const mintBytes = bytes.subarray(11, 43);
  const adminBytes = bytes.subarray(43, 75);
  const adminRevoked = bytes[75] !== 0;
  const shareholderCount = view.getUint32(76, true);

  if (shareholderCount > MAX_SHAREHOLDERS) {
    throw new Error(
      `SharingConfig shareholderCount ${shareholderCount} exceeds maximum ${MAX_SHAREHOLDERS}`
    );
  }

  const requiredSize = FEE_SHARING_HEADER_SIZE + shareholderCount * SHAREHOLDER_ENTRY_SIZE;
  if (bytes.length < requiredSize) {
    throw new Error(
      `SharingConfig truncated: ${shareholderCount} shareholders require ${requiredSize} bytes (got ${bytes.length})`
    );
  }

  const shareholders = [];
  let totalBps = 0;
  for (let i = 0; i < shareholderCount; i++) {
    const entryOffset = FEE_SHARING_HEADER_SIZE + i * SHAREHOLDER_ENTRY_SIZE;
    const pubkeyBytes = bytes.subarray(entryOffset, entryOffset + 32);
    const bps = view.getUint16(entryOffset + 32, true);
    totalBps += bps;
    shareholders.push({
      pubkeyHex: bytesToHex(pubkeyBytes),
      pubkeyBase58: encodeBase58(pubkeyBytes),
      bps
    });
  }

  return {
    bump: bytes[8],
    version: bytes[9],
    status: active ? 'active' : 'paused',
    active,
    mintHex: bytesToHex(mintBytes),
    mintBase58: encodeBase58(mintBytes),
    adminHex: bytesToHex(adminBytes),
    adminBase58: encodeBase58(adminBytes),
    adminRevoked,
    shareholders,
    totalBps,
    validSum: totalBps === BPS_DENOMINATOR
  };
}

/**
 * Decode a pump.fun BondingCurve account.
 *
 * Byte offsets:
 * - 0..7:   Anchor discriminator [23, 183, 248, 55, 96, 216, 172, 96]
 * - 8..15:  virtualTokenReserves (u64 LE)
 * - 16..23: virtualSolReserves (u64 LE)
 * - 24..31: realTokenReserves (u64 LE)
 * - 32..39: realSolReserves (u64 LE)
 * - 40..47: tokenTotalSupply (u64 LE)
 * - 48:     complete (u8; 0 = active, 1 = graduated)
 * - 49..80: creator (32B)
 */
export function decodeBondingCurve(input) {
  const bytes = toUint8Array(input);
  if (bytes.length < BONDING_CURVE_MIN_SIZE) {
    throw new Error(
      `BondingCurve account must be at least ${BONDING_CURVE_MIN_SIZE} bytes (got ${bytes.length})`
    );
  }

  for (let i = 0; i < BONDING_CURVE_DISCRIMINATOR.length; i++) {
    if (bytes[i] !== BONDING_CURVE_DISCRIMINATOR[i]) {
      throw new Error(
        `Invalid BondingCurve discriminator at byte ${i}: expected ${BONDING_CURVE_DISCRIMINATOR[i]}, got ${bytes[i]}`
      );
    }
  }

  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const virtualTokenReserves = view.getBigUint64(8, true);
  const virtualSolReserves = view.getBigUint64(16, true);
  const realTokenReserves = view.getBigUint64(24, true);
  const realSolReserves = view.getBigUint64(32, true);
  const tokenTotalSupply = view.getBigUint64(40, true);
  const completeByte = bytes[48];
  if (completeByte !== 0 && completeByte !== 1) {
    throw new Error(`Invalid BondingCurve complete byte ${completeByte} at offset 48 (expected 0 or 1)`);
  }
  const complete = completeByte === 1;
  const creatorBytes = bytes.subarray(49, 81);
  const hasActiveReserves =
    !complete &&
    virtualTokenReserves > 0n &&
    virtualSolReserves > 0n &&
    realTokenReserves > 0n;
  const validSupply = tokenTotalSupply > 0n && realTokenReserves <= tokenTotalSupply;

  return {
    virtualTokenReserves: virtualTokenReserves.toString(),
    virtualSolReserves: virtualSolReserves.toString(),
    realTokenReserves: realTokenReserves.toString(),
    realSolReserves: realSolReserves.toString(),
    tokenTotalSupply: tokenTotalSupply.toString(),
    complete,
    graduated: complete,
    creatorHex: bytesToHex(creatorBytes),
    creatorBase58: encodeBase58(creatorBytes),
    hasActiveReserves,
    validSupply,
    safe: validSupply && (complete || hasActiveReserves),
    byteLength: bytes.length
  };
}

/** `MaybeNull<Pubkey>`: all-zero bytes mean the authority is absent (revoked). */
function readOptionalPubkey(bytes, off) {
  const key = bytes.subarray(off, off + 32);
  return key.every((b) => b === 0) ? null : encodeBase58(key);
}

function expectPayloadSize(name, bytes, size) {
  if (bytes.length !== size) {
    throw new Error(`${name} payload must be ${size} bytes (got ${bytes.length})`);
  }
}

function readTransferFee(view, off) {
  return {
    epoch: view.getBigUint64(off, true).toString(),
    maximumFee: view.getBigUint64(off + 8, true).toString(),
    transferFeeBps: view.getUint16(off + 16, true)
  };
}

/**
 * Decode a Token-2022 `TransferFeeConfig` TLV payload (type 1, 108 bytes).
 * Mirrors `decodeTransferFeeConfigPayload` in MintProof/TransferFee.lean.
 */
export function decodeTransferFeeConfig(input) {
  const bytes = toUint8Array(input);
  expectPayloadSize('TransferFeeConfig', bytes, 108);
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  return {
    transferFeeConfigAuthority: readOptionalPubkey(bytes, 0),
    withdrawWithheldAuthority: readOptionalPubkey(bytes, 32),
    withheldAmount: view.getBigUint64(64, true).toString(),
    olderTransferFee: readTransferFee(view, 72),
    newerTransferFee: readTransferFee(view, 90)
  };
}

/** `TransferFee::calculate_fee` (mirrors `computeTransferFee`): min(ceil(amount * bps / 10000), maximumFee). */
export function calculateTransferFee(amount, fee) {
  const amt = BigInt(amount);
  const bps = BigInt(fee.transferFeeBps);
  if (bps === 0n || amt === 0n) return 0n;
  const raw = (amt * bps + 9999n) / 10000n;
  const max = BigInt(fee.maximumFee);
  return raw < max ? raw : max;
}

/** `TransferFeeConfig::get_epoch_fee` (mirrors `effectiveFee`): newer applies once epoch >= newer.epoch. */
export function getEpochFee(config, epoch) {
  return BigInt(epoch) >= BigInt(config.newerTransferFee.epoch) ? config.newerTransferFee : config.olderTransferFee;
}

/** Decode `PermanentDelegate` (type 12, 32 bytes). */
export function decodePermanentDelegate(input) {
  const bytes = toUint8Array(input);
  expectPayloadSize('PermanentDelegate', bytes, 32);
  return { delegate: readOptionalPubkey(bytes, 0) };
}

/** Decode `MintCloseAuthority` (type 3, 32 bytes). */
export function decodeMintCloseAuthority(input) {
  const bytes = toUint8Array(input);
  expectPayloadSize('MintCloseAuthority', bytes, 32);
  return { closeAuthority: readOptionalPubkey(bytes, 0) };
}

const ACCOUNT_STATES = ['uninitialized', 'initialized', 'frozen'];

/** Decode `DefaultAccountState` (type 6, 1 byte AccountState: 0 Uninitialized, 1 Initialized, 2 Frozen). */
export function decodeDefaultAccountState(input) {
  const bytes = toUint8Array(input);
  expectPayloadSize('DefaultAccountState', bytes, 1);
  const state = ACCOUNT_STATES[bytes[0]];
  if (!state) throw new Error(`Invalid DefaultAccountState value ${bytes[0]}`);
  return { state, stateRaw: bytes[0] };
}

/** Decode `TransferHook` (type 14, 64 bytes): authority then hook program id. */
export function decodeTransferHook(input) {
  const bytes = toUint8Array(input);
  expectPayloadSize('TransferHook', bytes, 64);
  return { authority: readOptionalPubkey(bytes, 0), programId: readOptionalPubkey(bytes, 32) };
}

/** Decode `Pausable` config (type 26, 33 bytes): authority then paused flag. */
export function decodePausable(input) {
  const bytes = toUint8Array(input);
  expectPayloadSize('Pausable', bytes, 33);
  if (bytes[32] > 1) throw new Error(`Invalid Pausable paused byte ${bytes[32]}`);
  return { authority: readOptionalPubkey(bytes, 0), paused: bytes[32] === 1 };
}

const PAYLOAD_DECODERS = Object.freeze({
  1: decodeTransferFeeConfig,
  3: decodeMintCloseAuthority,
  6: decodeDefaultAccountState,
  9: (bytes) => (expectPayloadSize('NonTransferable', bytes, 0), {}),
  12: decodePermanentDelegate,
  14: decodeTransferHook,
  26: decodePausable
});

/**
 * Scan Token-2022 TLV extensions starting after byte 166 when account length > 165 bytes.
 *
 * Byte offsets:
 * - 0..81:   Base SPL Mint layout (82 bytes)
 * - 82..164: Zero padding to SPL Token Account size (83 bytes)
 * - 165:     AccountType tag (1 = Mint)
 * - 166..:   TLV sequence: [u16 LE type][u16 LE length][length bytes value]
 */
export function scanToken2022Extensions(input) {
  const bytes = toUint8Array(input);
  if (bytes.length <= TOKEN_2022_ACCOUNT_TYPE_OFFSET) {
    return {
      hasTlvArea: false,
      accountType: null,
      extensions: [],
      dangerous: [],
      unknownTypes: [],
      hasUnknownExtensions: false,
      safe: true,
      malformed: false,
      error: null,
      byteLength: bytes.length
    };
  }

  const accountType = bytes[TOKEN_2022_ACCOUNT_TYPE_OFFSET];
  if (accountType !== TOKEN_2022_ACCOUNT_TYPE_MINT) {
    return {
      hasTlvArea: true,
      accountType,
      extensions: [],
      dangerous: [],
      unknownTypes: [],
      hasUnknownExtensions: false,
      safe: false,
      malformed: true,
      error: `Invalid Token-2022 AccountType byte ${accountType} at offset ${TOKEN_2022_ACCOUNT_TYPE_OFFSET} (expected ${TOKEN_2022_ACCOUNT_TYPE_MINT} for Mint)`,
      byteLength: bytes.length
    };
  }

  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const extensions = [];
  const dangerous = [];
  let offset = TOKEN_2022_TLV_START_OFFSET;
  let malformed = false;
  let error = null;

  while (offset < bytes.length) {
    if (offset + 2 > bytes.length) {
      malformed = true;
      error = `Truncated Token-2022 TLV header at offset ${offset}: ${bytes.length - offset} byte(s) remaining`;
      break;
    }

    const type = view.getUint16(offset, true);
    if (type === 0) {
      break;
    }

    if (offset + 4 > bytes.length) {
      malformed = true;
      error = `Truncated Token-2022 TLV length field for extension type ${type} at offset ${offset}`;
      break;
    }

    const length = view.getUint16(offset + 2, true);
    const valueOffset = offset + 4;
    const endOffset = valueOffset + length;

    if (endOffset > bytes.length) {
      malformed = true;
      error = `Truncated Token-2022 TLV payload for extension type ${type} at offset ${offset}: declares ${length} bytes, only ${bytes.length - valueOffset} remaining`;
      break;
    }

    const known = isKnownExtensionType(type);
    const dangerInfo = TOKEN_2022_DANGEROUS_EXTENSIONS[type] ?? null;
    const name = known ? TOKEN_2022_EXTENSION_NAMES[type] : `UnknownExtension(${type})`;
    const label = dangerInfo?.label ?? name;
    let decoded = null;
    const decoder = PAYLOAD_DECODERS[type];
    if (decoder) {
      try {
        decoded = decoder(bytes.subarray(valueOffset, endOffset));
      } catch (err) {
        malformed = true;
        error = `Malformed ${name} payload at offset ${offset}: ${err.message}`;
      }
    }
    const entry = {
      type,
      name,
      label,
      known,
      offset,
      valueOffset,
      length,
      endOffset,
      byteRange: `${offset}..${endOffset - 1}`,
      dangerous: Boolean(dangerInfo),
      severity: dangerInfo?.severity ?? 'info',
      reason: dangerInfo?.reason ?? null,
      decoded
    };

    extensions.push(entry);
    if (dangerInfo) {
      dangerous.push(entry);
    }
    if (malformed) {
      break;
    }

    offset = endOffset;
  }

  const unknownTypes = extensions.filter((e) => !e.known).map((e) => e.type);
  return {
    hasTlvArea: true,
    accountType,
    extensions,
    dangerous,
    unknownTypes,
    hasUnknownExtensions: unknownTypes.length > 0,
    // Mirrors isStrictToken2022Safe's extension half: no dangerous and no unknown tags.
    safe: !malformed && dangerous.length === 0 && unknownTypes.length === 0,
    malformed,
    error,
    byteLength: bytes.length
  };
}

/** Classify a scan the way the API reports it: malformed > unknown-extensions > flagged > clean. */
export function extensionScanStatus(scan) {
  if (!scan) return 'clean';
  if (scan.malformed) return 'malformed';
  if (scan.unknownTypes.length > 0) return 'unknown-extensions';
  if (scan.dangerous.length > 0) return 'flagged';
  return 'clean';
}

/** Label an SPL Token program owner pubkey. */
export function labelTokenProgram(programId) {
  if (programId === SPL_TOKEN_PROGRAM_ID) return 'SPL Token';
  if (programId === TOKEN_2022_PROGRAM_ID) return 'Token-2022';
  return programId || 'Unknown Program';
}

/**
 * One JSON-RPC POST. Never retries: an HTTP 429 throws `RPC_RATE_LIMITED` at once so a
 * throttled upstream sees exactly one call per request (no retry amplification).
 */
export async function rpcRequest(
  method,
  params,
  { rpcUrl = DEFAULT_RPC_URL, fetchImpl = globalThis.fetch, timeoutMs = 8000 } = {}
) {
  if (typeof fetchImpl !== 'function') {
    throw new MintProofError('RPC_UNAVAILABLE', 'No fetch implementation available', 503);
  }
  const controller = typeof AbortController === 'function' ? new AbortController() : null;
  const timer = controller ? setTimeout(() => controller.abort(), timeoutMs) : null;
  try {
    let response;
    try {
      response = await fetchImpl(rpcUrl, {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params }),
        signal: controller ? controller.signal : undefined
      });
    } catch (err) {
      // Error text can carry the RPC URL (an API key); keep only the error class.
      const what = err?.name === 'AbortError' ? `timed out after ${timeoutMs}ms` : 'network error';
      throw new MintProofError('RPC_UNAVAILABLE', `Solana RPC ${method} ${what}`, 503);
    }
    if (response.status === 429) {
      throw new MintProofError('RPC_RATE_LIMITED', `Solana RPC ${method} rate limited (HTTP 429)`, 503);
    }
    if (!response.ok) {
      const status = Number.isSafeInteger(response.status) ? response.status : 'unknown';
      throw new MintProofError('RPC_UNAVAILABLE', `Solana RPC ${method} HTTP ${status}`, 503);
    }
    let payload;
    try {
      payload = await response.json();
    } catch {
      throw new MintProofError('RPC_UNAVAILABLE', `Solana RPC ${method} returned invalid JSON`, 503);
    }
    if (payload?.error) {
      // Provider error text can echo the RPC URL (an API key); emit fixed text and a numeric code only.
      const providerCode = Number.isSafeInteger(payload.error.code) ? payload.error.code : 'unknown';
      const code = providerCode === 429 ? 'RPC_RATE_LIMITED' : 'RPC_UNAVAILABLE';
      throw new MintProofError(code, `Solana RPC ${method} returned error code ${providerCode}`, 503);
    }
    return payload?.result;
  } finally {
    if (timer !== null) clearTimeout(timer);
  }
}

/**
 * Fetch several accounts in ONE `getMultipleAccounts` call (base64, confirmed).
 * Returns `{ slot, accounts }`; each account is `null` (absent) or `{ owner, lamports, data }`.
 */
export async function fetchMultipleAccounts(addresses, options = {}) {
  for (const address of addresses) {
    if (!isValidSolanaAddress(address)) {
      throw new MintProofError('INVALID_ADDRESS', `Invalid Solana address: ${address}`, 400);
    }
  }
  const result = await rpcRequest(
    'getMultipleAccounts',
    [addresses, { encoding: 'base64', commitment: 'confirmed' }],
    options
  );
  const values = result?.value;
  if (!Array.isArray(values) || values.length !== addresses.length) {
    throw new MintProofError('RPC_UNAVAILABLE', 'Solana RPC getMultipleAccounts returned a malformed result', 503);
  }
  const accounts = values.map((value) => {
    if (!value) return null;
    const encoded = Array.isArray(value.data) ? value.data[0] : value.data;
    return { owner: value.owner, lamports: value.lamports ?? 0, data: decodeBase64(encoded) };
  });
  return { slot: result?.context?.slot ?? null, accounts };
}

/** Current cluster epoch via one `getEpochInfo` call. */
export async function fetchEpoch(options = {}) {
  const result = await rpcRequest('getEpochInfo', [{ commitment: 'confirmed' }], options);
  if (!Number.isSafeInteger(result?.epoch)) {
    throw new MintProofError('RPC_UNAVAILABLE', 'Solana RPC getEpochInfo returned a malformed result', 503);
  }
  return result.epoch;
}

/** Canonical pump.fun SharingConfig PDA for `mint`: ["sharing-config", mint] under the fees program. */
export async function deriveSharingConfigAddress(mintAddress) {
  const { address } = await findProgramAddress(
    [new TextEncoder().encode(SHARING_CONFIG_SEED), decodeBase58(mintAddress)],
    decodeBase58(PUMP_FEE_PROGRAM_ID)
  );
  return encodeBase58(address);
}

function escapeLeanString(value) {
  return String(value ?? '')
    .replace(/\\/g, '\\\\')
    .replace(/"/g, '\\"')
    .replace(/\r/g, '')
    .replace(/\n/g, ' ');
}

function sanitizeNamespaceId(mint) {
  const cleaned = String(mint ?? 'Mint').replace(/[^A-Za-z0-9]/g, '');
  const prefix = cleaned.slice(0, 12) || 'Observed';
  return `Mint_${prefix}`;
}

/**
 * Generate a standalone, self-contained Lean 4 source file (zero imports,
 * zero `sorry`, zero custom `axiom`) that proves the observed properties of a
 * decoded Solana Mint account (plus optional Token-2022 TLV extensions,
 * pump.fun SharingConfig, and pump.fun BondingCurve).
 */
export function generateLeanProof({
  mint,
  programLabel = 'SPL Token',
  mintDecoded,
  feeConfigDecoded = null,
  extensionsDecoded = null,
  bondingCurveDecoded = null,
  slot = 0,
  epoch = null
}) {
  if (!mintDecoded) {
    throw new Error('mintDecoded is required to generate a Lean proof');
  }

  const ns = sanitizeNamespaceId(mint);
  const safeMintStr = escapeLeanString(mint);
  const safeProgStr = escapeLeanString(programLabel);
  const slotNat = Math.max(0, Number.isFinite(Number(slot)) ? Math.trunc(Number(slot)) : 0);
  const supplyStr = String(mintDecoded.supply ?? '0');
  if (!/^\d+$/.test(supplyStr)) {
    throw new Error(`Invalid supply value: ${supplyStr}`);
  }
  const decimalsNum = Number(mintDecoded.decimals ?? 0);
  const initBool = mintDecoded.initialized ? 'true' : 'false';
  const mintOpt = Number(mintDecoded.mintAuthorityOption);
  const freezeOpt = Number(mintDecoded.freezeAuthorityOption);

  const lines = [
    `-- Auto-generated by @leansvm/mint-proof`,
    `-- Mint: ${safeMintStr}`,
    `-- Program: ${safeProgStr}`,
    `-- Slot: ${slotNat}`,
    `-- Standalone Lean 4 certificate (core Lean only). The kernel checks the predicates`,
    `-- below against the observed values; the values themselves are RPC data and trusted.`,
    ``,
    `namespace ${ns}`,
    ``,
    `structure ObservedMint where`,
    `  address : String`,
    `  program : String`,
    `  slot : Nat`,
    `  mintAuthorityOption : UInt32`,
    `  supply : UInt64`,
    `  decimals : UInt8`,
    `  isInitialized : Bool`,
    `  freezeAuthorityOption : UInt32`,
    `  deriving DecidableEq`,
    ``,
    `def isMintAuthorityRevoked (m : ObservedMint) : Bool :=`,
    `  m.mintAuthorityOption == 0`,
    ``,
    `def isFreezeAuthorityRevoked (m : ObservedMint) : Bool :=`,
    `  m.freezeAuthorityOption == 0`,
    ``,
    `def canMintTokens (m : ObservedMint) : Prop :=`,
    `  m.isInitialized = true ∧ m.mintAuthorityOption ≠ 0`,
    ``,
    `def canFreezeAccount (m : ObservedMint) : Prop :=`,
    `  m.isInitialized = true ∧ m.freezeAuthorityOption ≠ 0`,
    ``,
    `def applyMintTo (m : ObservedMint) (delta : UInt64) : ObservedMint :=`,
    `  if m.isInitialized && m.mintAuthorityOption != 0 then`,
    `    { m with supply := m.supply + delta }`,
    `  else`,
    `    m`,
    ``,
    `def isMintSafe (m : ObservedMint) : Bool :=`,
    `  m.isInitialized && isMintAuthorityRevoked m && isFreezeAuthorityRevoked m`,
    ``,
    `def observedMint : ObservedMint := {`,
    `  address := "${safeMintStr}"`,
    `  program := "${safeProgStr}"`,
    `  slot := ${slotNat}`,
    `  mintAuthorityOption := ${mintOpt}`,
    `  supply := ${supplyStr}`,
    `  decimals := ${decimalsNum}`,
    `  isInitialized := ${initBool}`,
    `  freezeAuthorityOption := ${freezeOpt}`,
    `}`,
    ``,
    `theorem observed_initialized : observedMint.isInitialized = ${initBool} := rfl`,
    ``,
    `theorem observed_mint_authority_option : observedMint.mintAuthorityOption = ${mintOpt} := rfl`,
    ``,
    `theorem observed_freeze_authority_option : observedMint.freezeAuthorityOption = ${freezeOpt} := rfl`,
    ``
  ];

  if (mintDecoded.mintRevoked) {
    lines.push(
      `theorem observed_mint_revoked : isMintAuthorityRevoked observedMint = true := by decide`,
      ``,
      `theorem observed_cannot_mint : ¬ canMintTokens observedMint := by`,
      `  intro ⟨_, hne⟩`,
      `  exact hne rfl`,
      ``,
      `theorem observed_supply_fixed (delta : UInt64) :`,
      `    (applyMintTo observedMint delta).supply = observedMint.supply := by`,
      `  simp [applyMintTo, observedMint]`,
      ``
    );
  } else {
    lines.push(
      `theorem observed_mint_authority_active : isMintAuthorityRevoked observedMint = false := by decide`,
      ``
    );
    if (mintDecoded.initialized) {
      lines.push(
        `theorem observed_can_mint : canMintTokens observedMint := by`,
        `  refine ⟨rfl, ?_⟩`,
        `  decide`,
        ``
      );
    }
  }

  if (mintDecoded.freezeRevoked) {
    lines.push(
      `theorem observed_freeze_revoked : isFreezeAuthorityRevoked observedMint = true := by decide`,
      ``,
      `theorem observed_cannot_freeze : ¬ canFreezeAccount observedMint := by`,
      `  intro ⟨_, hne⟩`,
      `  exact hne rfl`,
      ``
    );
  } else {
    lines.push(
      `theorem observed_freeze_authority_active : isFreezeAuthorityRevoked observedMint = false := by decide`,
      ``
    );
    if (mintDecoded.initialized) {
      lines.push(
        `theorem observed_can_freeze : canFreezeAccount observedMint := by`,
        `  refine ⟨rfl, ?_⟩`,
        `  decide`,
        ``
      );
    }
  }

  if (mintDecoded.initialized && mintDecoded.mintRevoked && mintDecoded.freezeRevoked) {
    lines.push(
      `theorem observed_mint_safe : isMintSafe observedMint = true := by decide`,
      ``
    );
  } else {
    lines.push(
      `theorem observed_mint_not_fully_revoked : isMintSafe observedMint = false := by decide`,
      ``
    );
  }

  if (feeConfigDecoded) {
    const activeBool = feeConfigDecoded.active ? 'true' : 'false';
    const adminRevokedBool = feeConfigDecoded.adminRevoked ? 'true' : 'false';
    const bpsList = (feeConfigDecoded.shareholders || []).map((s) => Number(s.bps));
    const bpsListLiteral = `[${bpsList.join(', ')}]`;
    const totalBps = bpsList.reduce((acc, v) => acc + v, 0);

    lines.push(
      `structure ObservedFeeConfig where`,
      `  active : Bool`,
      `  adminRevoked : Bool`,
      `  shareholderBps : List Nat`,
      `  deriving DecidableEq`,
      ``,
      `def totalBps : List Nat → Nat`,
      `  | [] => 0`,
      `  | b :: rest => b + totalBps rest`,
      ``,
      `def applyAdminUpdate (cfg : ObservedFeeConfig) (newShares : List Nat) : ObservedFeeConfig :=`,
      `  if cfg.adminRevoked then cfg else { cfg with shareholderBps := newShares }`,
      ``,
      `def observedFeeConfig : ObservedFeeConfig := {`,
      `  active := ${activeBool}`,
      `  adminRevoked := ${adminRevokedBool}`,
      `  shareholderBps := ${bpsListLiteral}`,
      `}`,
      ``,
      `theorem observed_fee_total_bps : totalBps observedFeeConfig.shareholderBps = ${totalBps} := by decide`,
      ``
    );

    if (feeConfigDecoded.validSum) {
      lines.push(
        `theorem observed_fee_shares_valid : totalBps observedFeeConfig.shareholderBps = ${BPS_DENOMINATOR} := by decide`,
        ``
      );
    } else {
      lines.push(
        `theorem observed_fee_shares_invalid : totalBps observedFeeConfig.shareholderBps ≠ ${BPS_DENOMINATOR} := by decide`,
        ``
      );
    }

    if (feeConfigDecoded.adminRevoked) {
      lines.push(
        `theorem observed_fee_admin_locked (newShares : List Nat) :`,
        `    applyAdminUpdate observedFeeConfig newShares = observedFeeConfig := by`,
        `  simp [applyAdminUpdate, observedFeeConfig]`,
        ``
      );
    } else {
      lines.push(
        `theorem observed_fee_admin_mutable : observedFeeConfig.adminRevoked = false := rfl`,
        ``
      );
    }
  }

  const effectiveExtensions =
    extensionsDecoded ?? (programLabel === 'Token-2022' ? scanToken2022Extensions(new Uint8Array(0)) : null);

  if (effectiveExtensions) {
    const extItems = (effectiveExtensions.extensions || []).map(
      (e) =>
        `{ extType := ${Number(e.type)}, length := ${Number(e.length)}, offset := ${Number(e.offset)} }`
    );
    const extListLiteral = extItems.length === 0 ? `[]` : `[${extItems.join(', ')}]`;
    const wellFormedBool = effectiveExtensions.malformed ? 'false' : 'true';
    const dangerTags = Object.keys(TOKEN_2022_DANGEROUS_EXTENSIONS).map((t) => `t == ${t}`).join(' || ');

    lines.push(
      `structure ObservedExtension where`,
      `  extType : UInt16`,
      `  length : UInt16`,
      `  offset : Nat`,
      `  deriving DecidableEq`,
      ``,
      `-- Mirrors MintProof.isKnownExtensionType / isDangerousExtensionType.`,
      `def isKnownExtensionType (t : UInt16) : Bool :=`,
      `  t != 0 && t ≤ ${TOKEN_2022_MAX_KNOWN_EXTENSION}`,
      ``,
      `def isDangerousExtensionType (t : UInt16) : Bool :=`,
      `  ${dangerTags}`,
      ``,
      `def hasNoDangerousExtensions (exts : List ObservedExtension) : Bool :=`,
      `  exts.all (fun e => !isDangerousExtensionType e.extType)`,
      ``,
      `def hasUnknownExtensions (exts : List ObservedExtension) : Bool :=`,
      `  exts.any (fun e => !isKnownExtensionType e.extType)`,
      ``,
      `def observedExtensionsWellFormed : Bool := ${wellFormedBool}`,
      ``,
      `def observedExtensions : List ObservedExtension := ${extListLiteral}`,
      ``
    );

    const flaggedTypes = new Set((effectiveExtensions.dangerous || []).map((d) => Number(d.type)));
    const hasUnknown = (effectiveExtensions.unknownTypes || []).length > 0;
    if (effectiveExtensions.malformed) {
      lines.push(`theorem observed_extensions_malformed : observedExtensionsWellFormed = false := rfl`, ``);
    } else {
      lines.push(`theorem observed_extensions_well_formed : observedExtensionsWellFormed = true := rfl`, ``);
      lines.push(
        flaggedTypes.size === 0
          ? `theorem observed_no_dangerous_extensions :\n    hasNoDangerousExtensions observedExtensions = true := by decide`
          : `theorem observed_dangerous_extensions_detected :\n    hasNoDangerousExtensions observedExtensions = false := by decide`,
        ``,
        hasUnknown
          ? `theorem observed_unknown_extensions :\n    hasUnknownExtensions observedExtensions = true := by decide`
          : `theorem observed_all_extensions_known :\n    hasUnknownExtensions observedExtensions = false := by decide`,
        ``
      );
      const named = { 12: 'permanent_delegate', 1: 'transfer_fee', 6: 'default_account_state', 14: 'transfer_hook' };
      for (const [tag, label] of Object.entries(named)) {
        if (flaggedTypes.has(Number(tag))) {
          lines.push(
            `theorem observed_${label}_flagged :`,
            `    observedExtensions.any (fun e => e.extType == ${tag}) = true := by decide`,
            ``
          );
        }
      }
      if (
        flaggedTypes.size === 0 &&
        !hasUnknown &&
        mintDecoded.initialized &&
        mintDecoded.mintRevoked &&
        mintDecoded.freezeRevoked
      ) {
        lines.push(
          `theorem observed_strict_token2022_safe :`,
          `    (isMintSafe observedMint && hasNoDangerousExtensions observedExtensions`,
          `      && !hasUnknownExtensions observedExtensions) = true := by decide`,
          ``
        );
      }
    }

    const transferFee = (effectiveExtensions.extensions || []).find((e) => e.type === 1 && e.decoded)?.decoded;
    if (transferFee) {
      const feeLiteral = (f) =>
        `{ epoch := ${f.epoch}, maximumFee := ${f.maximumFee}, bps := ${Number(f.transferFeeBps)} }`;
      lines.push(
        `structure ObservedTransferFee where`,
        `  epoch : Nat`,
        `  maximumFee : Nat`,
        `  bps : Nat`,
        `  deriving DecidableEq`,
        ``,
        `-- Mirrors MintProof.computeTransferFee (Token-2022 TransferFee::calculate_fee).`,
        `def computeTransferFee (amount : Nat) (f : ObservedTransferFee) : Nat :=`,
        `  if f.bps = 0 ∨ amount = 0 then 0 else min ((amount * f.bps + 9999) / 10000) f.maximumFee`,
        ``,
        `def olderTransferFee : ObservedTransferFee := ${feeLiteral(transferFee.olderTransferFee)}`,
        ``,
        `def newerTransferFee : ObservedTransferFee := ${feeLiteral(transferFee.newerTransferFee)}`,
        ``,
        `-- Mirrors MintProof.effectiveFee (TransferFeeConfig::get_epoch_fee).`,
        `def effectiveFee (epoch : Nat) : ObservedTransferFee :=`,
        `  if newerTransferFee.epoch ≤ epoch then newerTransferFee else olderTransferFee`,
        ``
      );
      if (epoch !== null && epoch !== undefined && /^\d+$/.test(String(epoch))) {
        const newerActive = BigInt(epoch) >= BigInt(transferFee.newerTransferFee.epoch);
        lines.push(
          `def observedEpoch : Nat := ${String(epoch)}`,
          ``,
          `theorem observed_effective_fee : effectiveFee observedEpoch = ${newerActive ? 'newerTransferFee' : 'olderTransferFee'} := by decide`,
          ``
        );
        const active = newerActive ? transferFee.newerTransferFee : transferFee.olderTransferFee;
        if (!newerActive && !chargesFee(active) && chargesFee(transferFee.newerTransferFee)) {
          lines.push(
            `theorem observed_scheduled_fee_increase :`,
            `    ((effectiveFee observedEpoch).bps = 0 ∨ (effectiveFee observedEpoch).maximumFee = 0) ∧`,
            `    observedEpoch < newerTransferFee.epoch ∧`,
            `    0 < computeTransferFee 1 (effectiveFee newerTransferFee.epoch) := by decide`,
            ``
          );
        }
      }
    }
  }

  if (bondingCurveDecoded) {
    const vTok = String(bondingCurveDecoded.virtualTokenReserves ?? '0');
    const vSol = String(bondingCurveDecoded.virtualSolReserves ?? '0');
    const rTok = String(bondingCurveDecoded.realTokenReserves ?? '0');
    const rSol = String(bondingCurveDecoded.realSolReserves ?? '0');
    const tot = String(bondingCurveDecoded.tokenTotalSupply ?? '0');
    const compBool = bondingCurveDecoded.complete ? 'true' : 'false';

    lines.push(
      `structure ObservedBondingCurve where`,
      `  virtualTokenReserves : UInt64`,
      `  virtualSolReserves : UInt64`,
      `  realTokenReserves : UInt64`,
      `  realSolReserves : UInt64`,
      `  tokenTotalSupply : UInt64`,
      `  complete : Bool`,
      `  deriving DecidableEq`,
      ``,
      `def observedBondingCurve : ObservedBondingCurve := {`,
      `  virtualTokenReserves := ${vTok}`,
      `  virtualSolReserves := ${vSol}`,
      `  realTokenReserves := ${rTok}`,
      `  realSolReserves := ${rSol}`,
      `  tokenTotalSupply := ${tot}`,
      `  complete := ${compBool}`,
      `}`,
      ``,
      `theorem observed_curve_complete_state : observedBondingCurve.complete = ${compBool} := rfl`,
      ``
    );

    if (bondingCurveDecoded.validSupply) {
      lines.push(
        `theorem observed_curve_supply_valid :`,
        `    (observedBondingCurve.tokenTotalSupply > 0 && observedBondingCurve.realTokenReserves ≤ observedBondingCurve.tokenTotalSupply) = true := by decide`,
        ``
      );
    }
  }

  lines.push(`end ${ns}`, ``);
  return lines.join('\n');
}

/**
 * Reject accounts that are not mints before decoding them: the owner must be SPL Token or
 * Token-2022, SPL Token mints are exactly 82 bytes, and Token-2022 mints are 82 bytes or
 * carry `AccountType::Mint` at byte 165 (a 165-byte account is a token account).
 */
export function assertMintAccount(owner, data) {
  if (owner !== SPL_TOKEN_PROGRAM_ID && owner !== TOKEN_2022_PROGRAM_ID) {
    throw new MintProofError(
      'INVALID_MINT_OWNER',
      `Account owner ${owner} is neither SPL Token nor Token-2022; not a mint`,
      422
    );
  }
  const len = data.length;
  const isMintSize =
    len === SPL_MINT_MIN_SIZE ||
    (owner === TOKEN_2022_PROGRAM_ID &&
      len > TOKEN_2022_ACCOUNT_TYPE_OFFSET &&
      data[TOKEN_2022_ACCOUNT_TYPE_OFFSET] === TOKEN_2022_ACCOUNT_TYPE_MINT);
  if (!isMintSize) {
    throw new MintProofError(
      'MALFORMED_MINT',
      `${labelTokenProgram(owner)} account of ${len} bytes is not a mint layout`,
      422
    );
  }
}

/**
 * Decide whether a fetched account may be used as the pump.fun SharingConfig for `mintAddress`.
 * Mirrors `feeConfigBindingValid` (MintProof/Safety.lean): canonical address, fees-program
 * owner, discriminator (inside the decoder) and decoded mint must all match.
 * `account` is `null` when the RPC reported no account at `checkedAddress`.
 */
export function evaluateFeeConfig({ mintAddress, canonicalAddress, checkedAddress, account }) {
  const base = {
    checkedAddress,
    canonicalAddress,
    canonicalPdaVerified: SHARING_CONFIG_PDA_VERIFIED,
    reason: null,
    decoded: null
  };
  const invalid = (reason, detail) => ({ ...base, status: 'invalid', reason, detail });
  if (!SHARING_CONFIG_PDA_VERIFIED) return { ...base, status: 'unknown' };
  if (checkedAddress !== canonicalAddress) return invalid('non-canonical-address', 'Not the ["sharing-config", mint] PDA');
  if (!account) return { ...base, status: 'absent' };
  if (account.owner !== PUMP_FEE_PROGRAM_ID) return invalid('wrong-owner', `Owner ${account.owner}`);
  if (!FEE_SHARING_DISCRIMINATOR.every((b, i) => account.data[i] === b)) {
    return invalid('bad-discriminator', 'Account data does not start with the SharingConfig discriminator');
  }
  let decoded;
  try {
    decoded = decodeFeeSharingConfig(account.data);
  } catch (err) {
    return invalid('malformed', err.message);
  }
  if (decoded.mintBase58 !== mintAddress) return invalid('wrong-mint', `Config is for mint ${decoded.mintBase58}`);
  return { ...base, status: 'valid', decoded };
}

const PROVEN_TEXT =
  'MintProof Lean 4.36.0 theorems hold on the modeled layouts; this live response was computed by the JS mirror. Pass ?includeLean=1 and compile the certificate with lean to kernel-check this account.';

// Mirrors MintProof.chargesFee: a zero rate or a zero cap charges nothing on every amount.
function chargesFee(f) {
  return Number(f.transferFeeBps) > 0 && BigInt(f.maximumFee) > 0n;
}

function feeIncrease(current, newer) {
  if (!chargesFee(newer)) return false;
  return (
    !chargesFee(current) ||
    Number(newer.transferFeeBps) > Number(current.transferFeeBps) ||
    BigInt(newer.maximumFee) > BigInt(current.maximumFee)
  );
}

function describeFee(f) {
  return `${f.transferFeeBps} bps (max ${f.maximumFee})`;
}

/**
 * Build the `GET /v1/mint/:address` response from already-fetched bytes. Facts and named
 * flags only: no pass/fail verdict. Throws `MintProofError` (422) for non-mint accounts.
 * `feeConfig` is the output of `evaluateFeeConfig`, or `{ status: 'fetch-failed', ... }`.
 */
export function buildMintReport({
  address,
  programId,
  data,
  slot = null,
  epoch = null,
  source = 'live-rpc',
  fallbackReason = null,
  feeConfig = null,
  fetchedAt = new Date().toISOString(),
  includeLean = false
}) {
  assertMintAccount(programId, data);
  let m;
  try {
    m = decodeMintAccount(data);
  } catch (err) {
    throw new MintProofError('MALFORMED_MINT', `Failed to decode mint layout: ${err.message}`, 422);
  }
  const program = labelTokenProgram(programId);
  const scan = programId === TOKEN_2022_PROGRAM_ID ? scanToken2022Extensions(data) : null;
  const ext = (type) => scan?.extensions.find((e) => e.type === type) ?? null;
  const decodedExt = (type) => ext(type)?.decoded ?? null;
  const flags = [];
  const flag = (id, severity, theorem, detail) => flags.push({ id, severity, theorem, detail });

  if (!m.initialized) flag('mint_uninitialized', 'warning', 'MintProof.mint_safety_sound', 'isInitialized = 0');
  if (!m.mintRevoked) {
    flag('mint_authority_active', 'info', 'MintProof.mint_authority_revoked', `Active mint authority: ${m.mintAuthorityBase58}`);
  }
  if (!m.freezeRevoked) {
    flag('freeze_authority_active', 'info', 'MintProof.freeze_authority_revoked', `Active freeze authority: ${m.freezeAuthorityBase58}`);
  }

  const pd = decodedExt(12);
  if (pd?.delegate) {
    flag('permanent_delegate_active', 'critical', 'MintProof.permanent_delegate_unsafe', `Permanent delegate ${pd.delegate} can move or burn any holder's tokens`);
  }

  const tf = decodedExt(1);
  let activeFee = null;
  let scheduledIncrease = false;
  if (tf) {
    activeFee = epoch === null ? null : getEpochFee(tf, epoch);
    const current = activeFee ?? tf.olderTransferFee;
    const pending = epoch === null || BigInt(epoch) < BigInt(tf.newerTransferFee.epoch);
    scheduledIncrease = pending && feeIncrease(current, tf.newerTransferFee);
    if (activeFee && chargesFee(activeFee)) {
      flag('transfer_fee_active', 'warning', 'MintProof.transfer_net_plus_fee_exact', `Transfers pay ${describeFee(activeFee)}; recipients receive amount minus fee`);
    }
    if (scheduledIncrease) {
      // scheduled_fee_detected needs a known epoch before the switch and a current fee that charges nothing.
      const theorem = epoch !== null && !chargesFee(current) ? 'MintProof.scheduled_fee_detected' : 'MintProof.transfer_fee_bounded';
      flag(
        'scheduled_transfer_fee',
        'warning',
        theorem,
        `Fee changes from ${describeFee(current)} to ${describeFee(tf.newerTransferFee)} at epoch ${tf.newerTransferFee.epoch} (current epoch ${epoch ?? 'unknown'})`
      );
    }
    if (tf.transferFeeConfigAuthority) {
      flag('transfer_fee_authority_active', 'warning', 'MintProof.set_transfer_fee_delayed_two_epochs', `Fee authority ${tf.transferFeeConfigAuthority} can set a new fee that applies two epochs later`);
    }
  }

  const mca = decodedExt(3);
  if (mca?.closeAuthority) {
    flag('mint_close_authority_active', 'warning', 'MintProof.strict_token2022_safety_sound', `Close authority ${mca.closeAuthority}`);
  }
  const das = decodedExt(6);
  if (das?.state === 'frozen') {
    flag('default_account_state_frozen', 'high', 'MintProof.default_account_state_unsafe', 'New token accounts start frozen');
  }
  const hook = decodedExt(14);
  if (hook?.programId) {
    flag('transfer_hook_active', 'high', 'MintProof.transfer_hook_flagged', `Transfer hook program ${hook.programId} (authority ${hook.authority ?? 'none'})`);
  } else if (hook?.authority) {
    flag('transfer_hook_authority_active', 'warning', 'MintProof.transfer_hook_flagged', `No hook program yet, but authority ${hook.authority} can set one`);
  }
  if (ext(9)) flag('non_transferable', 'high', 'MintProof.strict_token2022_safety_sound', 'Holders cannot transfer this token');
  const pausable = decodedExt(26);
  if (pausable?.paused) flag('mint_paused', 'high', 'MintProof.strict_token2022_safety_sound', 'Transfers are paused');
  if (pausable?.authority) {
    flag('pause_authority_active', 'warning', 'MintProof.strict_token2022_safety_sound', `Pause authority ${pausable.authority}`);
  }
  for (const type of scan?.unknownTypes ?? []) {
    flag('unknown_token2022_extension', 'warning', 'MintProof.unknown_extension_blocks_clean_classification', `Unrecognized extension tag ${type}`);
  }
  if (scan?.malformed) {
    flag('malformed_token2022_extensions', 'critical', 'MintProof.strict_token2022_safety_sound', scan.error);
  }

  const fee = feeConfig ?? { status: 'unknown', reason: null, decoded: null };
  if (fee.status === 'invalid') {
    flag('fee_config_invalid', 'warning', 'MintProof.fee_config_binding_sound', `${fee.reason}: ${fee.detail ?? ''}`.trim());
  } else if (fee.status === 'valid') {
    if (!fee.decoded.adminRevoked) {
      flag('fee_sharing_admin_active', 'info', 'MintProof.fee_admin_locked', `Admin ${fee.decoded.adminBase58} can change the fee split`);
    }
    if (!fee.decoded.validSum) {
      flag('fee_sharing_bps_sum_invalid', 'warning', 'MintProof.fee_shares_valid_sum', `Shareholder bps sum to ${fee.decoded.totalBps}`);
    }
  }

  const scanStatus = extensionScanStatus(scan);
  const summary =
    `${m.initialized ? 'Initialized' : 'Uninitialized'} ${program} mint with ` +
    `${m.mintRevoked ? 'revoked' : 'active'} mint authority and ` +
    `${m.freezeRevoked ? 'revoked' : 'active'} freeze authority.` +
    (scan ? ` Token-2022 extension scan: ${scanStatus}.` : '');

  const report = {
    ok: true,
    apiVersion: 'v1',
    address,
    slot,
    epoch,
    program,
    programId,
    source,
    extensionScanStatus: scanStatus,
    feeConfigStatus: fee.status,
    summary,
    mint: {
      initialized: m.initialized,
      supply: m.supply,
      decimals: m.decimals,
      mintAuthority: m.mintAuthorityBase58,
      mintAuthorityRevoked: m.mintRevoked,
      freezeAuthority: m.freezeAuthorityBase58,
      freezeAuthorityRevoked: m.freezeRevoked
    },
    extensions: {
      hasTlvArea: Boolean(scan?.hasTlvArea),
      error: scan?.error ?? null,
      unknownTypes: scan?.unknownTypes ?? [],
      permanentDelegate: { present: Boolean(ext(12)), active: Boolean(pd?.delegate), delegate: pd?.delegate ?? null },
      transferFee: {
        present: Boolean(ext(1)),
        configAuthorityRevoked: !tf?.transferFeeConfigAuthority,
        configAuthority: tf?.transferFeeConfigAuthority ?? null,
        withdrawAuthority: tf?.withdrawWithheldAuthority ?? null,
        withheldAmount: tf?.withheldAmount ?? null,
        activeFee,
        olderFee: tf?.olderTransferFee ?? null,
        newerFee: tf?.newerTransferFee ?? null,
        scheduledIncrease
      },
      mintCloseAuthority: { present: Boolean(ext(3)), authority: mca?.closeAuthority ?? null },
      defaultAccountState: { present: Boolean(ext(6)), state: das?.state ?? null },
      transferHook: { present: Boolean(ext(14)), authority: hook?.authority ?? null, programId: hook?.programId ?? null },
      nonTransferable: { present: Boolean(ext(9)) },
      pausable: { present: Boolean(ext(26)), authority: pausable?.authority ?? null, paused: pausable?.paused ?? null },
      all: (scan?.extensions ?? []).map((e) => ({
        type: e.type,
        name: e.name,
        known: e.known,
        dangerous: e.dangerous,
        offset: e.offset,
        length: e.length
      }))
    },
    pumpFeeSharing: {
      status: fee.status,
      reason: fee.reason ?? null,
      checkedAddress: fee.checkedAddress ?? null,
      canonicalAddress: fee.canonicalAddress ?? null,
      canonicalPdaVerified: SHARING_CONFIG_PDA_VERIFIED,
      decoded: fee.decoded
        ? {
            version: fee.decoded.version,
            status: fee.decoded.status,
            admin: fee.decoded.adminBase58,
            adminRevoked: fee.decoded.adminRevoked,
            shareholders: fee.decoded.shareholders.map((s) => ({ address: s.pubkeyBase58, bps: s.bps })),
            totalBps: fee.decoded.totalBps
          }
        : null
    },
    flags,
    proven: [PROVEN_TEXT],
    trusted: [
      `RPC node honesty at slot ${slot ?? 'unknown'} (commitment: confirmed)`,
      'MintProof Lean model accuracy relative to on-chain SPL Token and Token-2022 programs',
      'JS decoder parity with MintProof Lean definitions',
      'pump.fun SharingConfig layout and PDA seeds from the published pump_fees IDL; PDA derivation (SHA-256) runs in JS',
      'Future program upgrades and off-account holder concentration or liquidity'
    ],
    fetchedAt
  };
  if (fallbackReason) report.fallbackReason = fallbackReason;
  if (includeLean) {
    report.leanSource = generateLeanProof({
      mint: address,
      programLabel: program,
      mintDecoded: m,
      feeConfigDecoded: fee.status === 'valid' ? fee.decoded : null,
      extensionsDecoded: scan,
      slot,
      epoch
    });
  }
  return report;
}

function errorResult(address, err, fetchedAt) {
  return {
    ok: false,
    apiVersion: 'v1',
    address: String(address ?? ''),
    error: err.message,
    errorCode: err.code,
    httpStatus: err.httpStatus,
    ...(err.httpStatus === 503 ? { retryAfter: 5 } : {}),
    fetchedAt
  };
}

/**
 * Inspect a mint over RPC and return `buildMintReport` output (or `{ ok: false, errorCode,
 * httpStatus }`). One `getMultipleAccounts` call fetches the mint and its canonical
 * SharingConfig PDA; `getEpochInfo` is called only when a TransferFeeConfig is present.
 * Nothing is retried. With `fallback: 'snapshot'` (the default, for the four presets only)
 * an RPC outage or 429 serves bundled bytes with `source: 'cached-snapshot'`; pass
 * `fallback: 'none'` for strict live behaviour.
 */
export async function inspectLiveMint(
  mintAddress,
  {
    rpcUrl = DEFAULT_RPC_URL,
    fetchImpl = globalThis.fetch,
    timeoutMs = 8000,
    feeConfigAddress = null,
    fallback = 'snapshot',
    includeLean = true
  } = {}
) {
  const fetchedAt = new Date().toISOString();
  const rpc = { rpcUrl, fetchImpl, timeoutMs };
  try {
    if (!isValidSolanaAddress(mintAddress)) {
      throw new MintProofError('INVALID_ADDRESS', `Invalid Solana mint address: ${mintAddress}`, 400);
    }
    if (feeConfigAddress && !isValidSolanaAddress(feeConfigAddress)) {
      throw new MintProofError('INVALID_ADDRESS', `Invalid fee config address: ${feeConfigAddress}`, 400);
    }
    const canonicalAddress = await deriveSharingConfigAddress(mintAddress);
    const checkedAddress = feeConfigAddress || canonicalAddress;
    const fetchFee = checkedAddress === canonicalAddress;

    let source = 'live-rpc';
    let fallbackReason = null;
    let slot;
    let owner;
    let data;
    let feeAccount = null;
    try {
      const res = await fetchMultipleAccounts(fetchFee ? [mintAddress, canonicalAddress] : [mintAddress], rpc);
      if (!res.accounts[0]) {
        throw new MintProofError('MINT_NOT_FOUND', `Mint account not found on-chain: ${mintAddress}`, 404);
      }
      ({ slot } = res);
      ({ owner, data } = res.accounts[0]);
      feeAccount = fetchFee ? res.accounts[1] : null;
    } catch (err) {
      const preset = PRESET_MINTS[mintAddress];
      if (fallback !== 'snapshot' || !preset || err?.httpStatus !== 503) throw err;
      source = 'cached-snapshot';
      fallbackReason = err.message;
      slot = preset.slot;
      owner = preset.programId;
      data = decodeBase64(preset.dataBase64);
    }

    assertMintAccount(owner, data);
    const hasTransferFee =
      owner === TOKEN_2022_PROGRAM_ID && scanToken2022Extensions(data).extensions.some((e) => e.type === 1 && e.decoded);
    const epoch = source === 'live-rpc' && hasTransferFee ? await fetchEpoch(rpc) : null;
    const feeConfig =
      source === 'live-rpc'
        ? evaluateFeeConfig({ mintAddress, canonicalAddress, checkedAddress, account: feeAccount })
        : {
            status: 'fetch-failed',
            reason: fallbackReason,
            checkedAddress,
            canonicalAddress,
            canonicalPdaVerified: SHARING_CONFIG_PDA_VERIFIED,
            decoded: null
          };

    return buildMintReport({
      address: mintAddress,
      programId: owner,
      data,
      slot,
      epoch,
      source,
      fallbackReason,
      feeConfig,
      fetchedAt,
      includeLean
    });
  } catch (err) {
    if (err instanceof MintProofError) return errorResult(mintAddress, err, fetchedAt);
    throw err;
  }
}
