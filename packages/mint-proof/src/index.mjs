/**
 * @leansvm/mint-proof
 *
 * Pure ESM (Node 24 + Cloudflare Workers, zero external dependencies) decoder,
 * live Solana RPC inspector, and standalone Lean 4 proof generator for
 * SPL Token / Token-2022 Mint accounts and pump.fun FeeSharingConfig accounts.
 */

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

export const TOKEN_2022_DANGEROUS_EXTENSIONS = Object.freeze({
  1: Object.freeze({
    type: 1,
    name: 'TransferFeeConfig',
    label: 'Transfer Fee',
    severity: 'high',
    reason: 'Protocol-level transfer fee can tax every token transfer'
  }),
  6: Object.freeze({
    type: 6,
    name: 'DefaultAccountState',
    label: 'Default Account State',
    severity: 'high',
    reason: 'New holder accounts can initialize frozen and block transfers'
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
  35: Object.freeze({
    type: 35,
    name: 'PermanentDelegate',
    label: 'Permanent Delegate',
    severity: 'critical',
    reason: 'Permanent delegate can transfer or burn tokens from any holder account'
  })
});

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
  35: 'PermanentDelegate'
});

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
 * Decode a pump.fun FeeSharingConfig account.
 *
 * Byte offsets:
 * - 0..7:   discriminator [216, 74, 9, 0, 56, 140, 93, 75]
 * - 10:     active (u8)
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
      `FeeSharingConfig account must be at least ${FEE_SHARING_HEADER_SIZE} bytes (got ${bytes.length})`
    );
  }

  for (let i = 0; i < FEE_SHARING_DISCRIMINATOR.length; i++) {
    if (bytes[i] !== FEE_SHARING_DISCRIMINATOR[i]) {
      throw new Error(
        `Invalid FeeSharingConfig discriminator at byte ${i}: expected ${FEE_SHARING_DISCRIMINATOR[i]}, got ${bytes[i]}`
      );
    }
  }

  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  const active = bytes[10] !== 0;
  const mintBytes = bytes.subarray(11, 43);
  const adminBytes = bytes.subarray(43, 75);
  const adminRevoked = bytes[75] !== 0;
  const shareholderCount = view.getUint32(76, true);

  if (shareholderCount > MAX_SHAREHOLDERS) {
    throw new Error(
      `FeeSharingConfig shareholderCount ${shareholderCount} exceeds maximum ${MAX_SHAREHOLDERS}`
    );
  }

  const requiredSize = FEE_SHARING_HEADER_SIZE + shareholderCount * SHAREHOLDER_ENTRY_SIZE;
  if (bytes.length < requiredSize) {
    throw new Error(
      `FeeSharingConfig truncated: ${shareholderCount} shareholders require ${requiredSize} bytes (got ${bytes.length})`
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

    const dangerInfo = TOKEN_2022_DANGEROUS_EXTENSIONS[type] ?? null;
    const name = dangerInfo?.name ?? TOKEN_2022_EXTENSION_NAMES[type] ?? `UnknownExtension(${type})`;
    const label = dangerInfo?.label ?? name;
    const entry = {
      type,
      name,
      label,
      offset,
      valueOffset,
      length,
      endOffset,
      byteRange: `${offset}..${endOffset - 1}`,
      dangerous: Boolean(dangerInfo),
      severity: dangerInfo?.severity ?? 'info',
      reason: dangerInfo?.reason ?? null
    };

    extensions.push(entry);
    if (dangerInfo) {
      dangerous.push(entry);
    }

    offset = endOffset;
  }

  return {
    hasTlvArea: true,
    accountType,
    extensions,
    dangerous,
    safe: !malformed && dangerous.length === 0,
    malformed,
    error,
    byteLength: bytes.length
  };
}

/** Label an SPL Token program owner pubkey. */
export function labelTokenProgram(programId) {
  if (programId === SPL_TOKEN_PROGRAM_ID) return 'SPL Token';
  if (programId === TOKEN_2022_PROGRAM_ID) return 'Token-2022';
  return programId || 'Unknown Program';
}

/**
 * Fetch a Solana account over JSON-RPC (`getAccountInfo` with base64 encoding).
 */
export async function fetchAccountInfo(
  address,
  { rpcUrl = DEFAULT_RPC_URL, fetchImpl = globalThis.fetch, timeoutMs = 8000 } = {}
) {
  if (!isValidSolanaAddress(address)) {
    throw new Error(`Invalid Solana address: ${address}`);
  }
  if (typeof fetchImpl !== 'function') {
    throw new Error('No fetch implementation available');
  }

  const controller = typeof AbortController === 'function' ? new AbortController() : null;
  const timer = controller ? setTimeout(() => controller.abort(), timeoutMs) : null;

  try {
    const response = await fetchImpl(rpcUrl, {
      method: 'POST',
      headers: { 'content-type': 'application/json' },
      body: JSON.stringify({
        jsonrpc: '2.0',
        id: 1,
        method: 'getAccountInfo',
        params: [address, { encoding: 'base64', commitment: 'confirmed' }]
      }),
      signal: controller ? controller.signal : undefined
    });

    if (!response.ok) {
      throw new Error(`Solana RPC HTTP ${response.status}`);
    }

    const payload = await response.json();
    if (payload.error) {
      throw new Error(`Solana RPC error ${payload.error.code}: ${payload.error.message}`);
    }

    const slot = payload.result?.context?.slot ?? null;
    const value = payload.result?.value ?? null;
    if (!value) {
      return { found: false, slot, owner: null, data: null, lamports: 0 };
    }

    const encodedData = Array.isArray(value.data) ? value.data[0] : value.data;
    return {
      found: true,
      slot,
      owner: value.owner,
      lamports: value.lamports ?? 0,
      executable: Boolean(value.executable),
      data: decodeBase64(encodedData)
    };
  } finally {
    if (timer !== null) {
      clearTimeout(timer);
    }
  }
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
 * pump.fun FeeSharingConfig, and pump.fun BondingCurve).
 */
export function generateLeanProof({
  mint,
  programLabel = 'SPL Token',
  mintDecoded,
  feeConfigDecoded = null,
  extensionsDecoded = null,
  bondingCurveDecoded = null,
  slot = 0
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
    `-- Standalone Lean 4 proof (pure Lean 4 core, kernel-checked).`,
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
    extensionsDecoded ??
    (programLabel === 'Token-2022'
      ? {
          hasTlvArea: false,
          accountType: null,
          extensions: [],
          dangerous: [],
          safe: true,
          malformed: false,
          error: null
        }
      : null);

  if (effectiveExtensions) {
    const extItems = (effectiveExtensions.extensions || []).map(
      (e) =>
        `{ extType := ${Number(e.type)}, length := ${Number(e.length)}, offset := ${Number(e.offset)} }`
    );
    const extListLiteral = extItems.length === 0 ? `[]` : `[${extItems.join(', ')}]`;
    const wellFormedBool = effectiveExtensions.malformed ? 'false' : 'true';

    lines.push(
      `structure ObservedExtension where`,
      `  extType : UInt16`,
      `  length : UInt16`,
      `  offset : Nat`,
      `  deriving DecidableEq`,
      ``,
      `def isDangerousExtensionType (t : UInt16) : Bool :=`,
      `  t == 1 || t == 6 || t == 12 || t == 14 || t == 35`,
      ``,
      `def isDangerousExtension (e : ObservedExtension) : Bool :=`,
      `  isDangerousExtensionType e.extType`,
      ``,
      `def hasNoDangerousExtensions (exts : List ObservedExtension) : Bool :=`,
      `  exts.all (fun e => !isDangerousExtension e)`,
      ``,
      `def observedExtensionsWellFormed : Bool := ${wellFormedBool}`,
      ``,
      `def observedExtensions : List ObservedExtension := ${extListLiteral}`,
      ``
    );

    if (effectiveExtensions.malformed) {
      lines.push(
        `theorem observed_extensions_malformed : observedExtensionsWellFormed = false := rfl`,
        ``
      );
    } else if ((effectiveExtensions.dangerous || []).length === 0) {
      lines.push(
        `theorem observed_extensions_well_formed : observedExtensionsWellFormed = true := rfl`,
        ``,
        `theorem observed_no_dangerous_extensions :`,
        `    hasNoDangerousExtensions observedExtensions = true := by decide`,
        ``
      );
      if (mintDecoded.initialized && mintDecoded.mintRevoked && mintDecoded.freezeRevoked) {
        lines.push(
          `theorem observed_strict_token2022_safe :`,
          `    (isMintSafe observedMint && hasNoDangerousExtensions observedExtensions) = true := by decide`,
          ``
        );
      }
    } else {
      lines.push(
        `theorem observed_dangerous_extensions_detected :`,
        `    hasNoDangerousExtensions observedExtensions = false := by decide`,
        ``
      );
      const flaggedTypes = new Set((effectiveExtensions.dangerous || []).map((d) => Number(d.type)));
      if (flaggedTypes.has(35) || flaggedTypes.has(12)) {
        lines.push(
          `theorem observed_permanent_delegate_flagged :`,
          `    observedExtensions.any (fun e => e.extType == 35 || e.extType == 12) = true := by decide`,
          ``
        );
      }
      if (flaggedTypes.has(1)) {
        lines.push(
          `theorem observed_transfer_fee_flagged :`,
          `    observedExtensions.any (fun e => e.extType == 1) = true := by decide`,
          ``
        );
      }
      if (flaggedTypes.has(6)) {
        lines.push(
          `theorem observed_default_account_state_flagged :`,
          `    observedExtensions.any (fun e => e.extType == 6) = true := by decide`,
          ``
        );
      }
      if (flaggedTypes.has(14)) {
        lines.push(
          `theorem observed_transfer_hook_flagged :`,
          `    observedExtensions.any (fun e => e.extType == 14) = true := by decide`,
          ``
        );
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

function buildChecks(mintDecoded, feeConfigDecoded, extensionsDecoded = null) {
  const checks = [
    {
      id: 'account_size',
      label: 'SPL Mint layout size (>= 82 bytes)',
      passed: mintDecoded.byteLength >= SPL_MINT_MIN_SIZE,
      detail: `${mintDecoded.byteLength} bytes`,
      offset: '0..81'
    },
    {
      id: 'is_initialized',
      label: 'Mint account initialized',
      passed: mintDecoded.initialized,
      detail: mintDecoded.initialized ? 'isInitialized = 1 (true)' : 'isInitialized = 0 (false)',
      offset: '45'
    },
    {
      id: 'mint_authority_revoked',
      label: 'Mint authority revoked (fixed supply)',
      passed: mintDecoded.mintRevoked,
      detail: mintDecoded.mintRevoked
        ? 'mintAuthorityOption = 0 (COption::None)'
        : `Active mint authority: ${mintDecoded.mintAuthorityBase58}`,
      offset: '0..3'
    },
    {
      id: 'freeze_authority_revoked',
      label: 'Freeze authority revoked',
      passed: mintDecoded.freezeRevoked,
      detail: mintDecoded.freezeRevoked
        ? 'freezeAuthorityOption = 0 (COption::None)'
        : `Active freeze authority: ${mintDecoded.freezeAuthorityBase58}`,
      offset: '46..49'
    },
    {
      id: 'supply_metadata',
      label: 'Supply and decimals decoded',
      passed: true,
      detail: `supply = ${mintDecoded.supply} raw units, decimals = ${mintDecoded.decimals}`,
      offset: '36..44'
    }
  ];

  if (extensionsDecoded) {
    if (extensionsDecoded.malformed) {
      checks.push({
        id: 'token2022_extensions',
        label: 'Token-2022 TLV extensions well-formed and safe',
        passed: false,
        detail: extensionsDecoded.error || 'Malformed Token-2022 TLV section',
        offset: '165..'
      });
    } else if (extensionsDecoded.dangerous.length > 0) {
      const flaggedSummary = extensionsDecoded.dangerous
        .map((d) => `${d.label} (type=${d.type} @ ${d.byteRange})`)
        .join('; ');
      checks.push({
        id: 'token2022_extensions',
        label: 'No dangerous Token-2022 extensions',
        passed: false,
        detail: `Flagged: ${flaggedSummary}`,
        offset: extensionsDecoded.dangerous.map((d) => d.byteRange).join(', ')
      });
    } else {
      const detail =
        extensionsDecoded.extensions.length === 0
          ? 'No TLV extensions present'
          : `${extensionsDecoded.extensions.length} benign extension(s): ${extensionsDecoded.extensions
              .map((e) => `${e.name}@${e.offset}`)
              .join(', ')}`;
      checks.push({
        id: 'token2022_extensions',
        label: 'No dangerous Token-2022 extensions',
        passed: true,
        detail,
        offset: extensionsDecoded.hasTlvArea ? '166..' : '0..164'
      });
    }
  }

  if (feeConfigDecoded) {
    checks.push(
      {
        id: 'fee_config_active',
        label: 'FeeSharingConfig active',
        passed: feeConfigDecoded.active,
        detail: feeConfigDecoded.active ? 'active = 1' : 'active = 0',
        offset: '10'
      },
      {
        id: 'fee_admin_revoked',
        label: 'FeeSharingConfig admin revoked',
        passed: feeConfigDecoded.adminRevoked,
        detail: feeConfigDecoded.adminRevoked
          ? 'adminRevoked = 1 (immutable)'
          : `Active admin: ${feeConfigDecoded.adminBase58}`,
        offset: '75'
      },
      {
        id: 'fee_shares_valid_sum',
        label: 'Fee shareholder bps sum equals 10,000',
        passed: feeConfigDecoded.validSum,
        detail: `${feeConfigDecoded.shareholders.length} shareholder(s), totalBps = ${feeConfigDecoded.totalBps}`,
        offset: '76..'
      }
    );
  }

  return checks;
}

/**
 * Inspect a live Solana mint account over RPC (falling back to cached mainnet
 * snapshot ONLY for preset mints when RPC is unreachable), decode its binary
 * layout, run byte-offset safety checks, and emit a standalone Lean 4 proof.
 */
export async function inspectLiveMint(
  mintAddress,
  {
    rpcUrl = DEFAULT_RPC_URL,
    fetchImpl = globalThis.fetch,
    timeoutMs = 8000,
    feeConfigAddress = null
  } = {}
) {
  const fetchedAt = new Date().toISOString();

  if (!isValidSolanaAddress(mintAddress)) {
    return {
      ok: false,
      mint: String(mintAddress ?? ''),
      slot: null,
      program: null,
      source: 'error',
      error: `Invalid Solana mint address: ${mintAddress}`,
      mintDecoded: null,
      feeConfigDecoded: null,
      checks: [],
      leanSource: '',
      fetchedAt
    };
  }

  let rawBytes;
  let slot;
  let programId;
  let source = 'live-rpc';
  let fallbackReason = null;

  try {
    const info = await fetchAccountInfo(mintAddress, { rpcUrl, fetchImpl, timeoutMs });
    if (!info.found || !info.data) {
      return {
        ok: false,
        mint: mintAddress,
        slot: info.slot,
        program: null,
        source: 'live-rpc',
        error: `Mint account not found on-chain: ${mintAddress}`,
        mintDecoded: null,
        feeConfigDecoded: null,
        checks: [],
        leanSource: '',
        fetchedAt
      };
    }
    rawBytes = info.data;
    slot = info.slot;
    programId = info.owner;
  } catch (err) {
    const preset = PRESET_MINTS[mintAddress];
    if (!preset) {
      return {
        ok: false,
        mint: mintAddress,
        slot: null,
        program: null,
        source: 'error',
        error: `RPC fetch failed: ${err instanceof Error ? err.message : String(err)}`,
        mintDecoded: null,
        feeConfigDecoded: null,
        checks: [],
        leanSource: '',
        fetchedAt
      };
    }
    rawBytes = decodeBase64(preset.dataBase64);
    slot = preset.slot;
    programId = preset.programId;
    source = 'cached-snapshot';
    fallbackReason = err instanceof Error ? err.message : String(err);
  }

  let mintDecoded;
  try {
    mintDecoded = decodeMintAccount(rawBytes);
  } catch (err) {
    return {
      ok: false,
      mint: mintAddress,
      slot,
      program: labelTokenProgram(programId),
      source,
      error: `Failed to decode SPL Mint layout: ${err instanceof Error ? err.message : String(err)}`,
      mintDecoded: null,
      feeConfigDecoded: null,
      checks: [],
      leanSource: '',
      fetchedAt
    };
  }

  let feeConfigDecoded = null;
  if (feeConfigAddress) {
    try {
      const feeInfo = await fetchAccountInfo(feeConfigAddress, { rpcUrl, fetchImpl, timeoutMs });
      if (feeInfo.found && feeInfo.data) {
        feeConfigDecoded = decodeFeeSharingConfig(feeInfo.data);
      }
    } catch {
      feeConfigDecoded = null;
    }
  }

  const program = labelTokenProgram(programId);
  const extensionsDecoded =
    programId === TOKEN_2022_PROGRAM_ID || rawBytes.length > TOKEN_2022_ACCOUNT_TYPE_OFFSET
      ? scanToken2022Extensions(rawBytes)
      : null;

  const checks = buildChecks(mintDecoded, feeConfigDecoded, extensionsDecoded);
  const leanSource = generateLeanProof({
    mint: mintAddress,
    programLabel: program,
    mintDecoded,
    feeConfigDecoded,
    extensionsDecoded,
    slot
  });

  const result = {
    ok: true,
    mint: mintAddress,
    slot,
    program,
    programId,
    source,
    mintDecoded,
    extensionsDecoded,
    feeConfigDecoded,
    checks,
    leanSource,
    fetchedAt
  };

  if (fallbackReason) {
    result.fallbackReason = fallbackReason;
  }

  return result;
}
