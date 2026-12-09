/**
 * Zero-dependency Solana transaction decoder and top-level instruction classifier.
 *
 * Wire format (mirrors AgentGuard/WireFormat.lean):
 *   https://solana.com/docs/core/transactions
 *   https://github.com/anza-xyz/solana-sdk/blob/master/short-vec/src/lib.rs            (compact-u16)
 *   https://github.com/anza-xyz/solana-sdk/blob/master/message/src/legacy.rs           (legacy sanitize)
 *   https://github.com/anza-xyz/solana-sdk/blob/master/message/src/versions/v0/mod.rs  (v0 sanitize, key order)
 *   https://github.com/anza-xyz/solana-sdk/blob/master/transaction/src/versioned/mod.rs (signature count rule)
 *   https://github.com/anza-xyz/solana-sdk/blob/master/address-lookup-table-interface/src/state.rs (ALT layout)
 *
 * Every malformed input throws `TxDecodeError`; nothing is guessed.
 */

export const SYSTEM_PROGRAM_ID = "11111111111111111111111111111111";
export const BPF_LOADER_UPGRADEABLE_ID = "BPFLoaderUpgradeab1e11111111111111111111111";
export const STAKE_PROGRAM_ID = "Stake11111111111111111111111111111111111111";
export const TOKEN_PROGRAM_ID = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
export const TOKEN_2022_PROGRAM_ID = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";
export const COMPUTE_BUDGET_PROGRAM_ID = "ComputeBudget111111111111111111111111111111";

export const MAX_TX_BYTES = 2048;
export const ALT_META_SIZE = 56;

export class TxDecodeError extends Error {}

const fail = (msg) => {
  throw new TxDecodeError(msg);
};

// ---------------------------------------------------------------------------
// Encodings (base58 copied from packages/mint-proof/src/index.mjs to stay zero-dep per package)
// ---------------------------------------------------------------------------

const BASE58_ALPHABET = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
const BASE58_MAP = new Int16Array(128).fill(-1);
for (let i = 0; i < BASE58_ALPHABET.length; i++) BASE58_MAP[BASE58_ALPHABET.charCodeAt(i)] = i;

export function decodeBase58(input) {
  if (typeof input !== "string" || input.length === 0) fail("Base58 input must be a non-empty string");
  let leadingZeros = 0;
  while (leadingZeros < input.length && input[leadingZeros] === "1") leadingZeros++;
  const size = Math.ceil((input.length * 733) / 1000) + 1;
  const b256 = new Uint8Array(size);
  for (let i = leadingZeros; i < input.length; i++) {
    const code = input.charCodeAt(i);
    const val = code < 128 ? BASE58_MAP[code] : -1;
    if (val === -1) fail(`Invalid Base58 character at index ${i}`);
    let carry = val;
    for (let j = size - 1; j >= 0; j--) {
      carry += 58 * b256[j];
      b256[j] = carry & 0xff;
      carry >>>= 8;
    }
  }
  let firstNonZero = 0;
  while (firstNonZero < size && b256[firstNonZero] === 0) firstNonZero++;
  const out = new Uint8Array(leadingZeros + (size - firstNonZero));
  out.set(b256.subarray(firstNonZero), leadingZeros);
  return out;
}

export function encodeBase58(bytes) {
  let leadingZeros = 0;
  while (leadingZeros < bytes.length && bytes[leadingZeros] === 0) leadingZeros++;
  const size = Math.ceil((bytes.length * 138) / 100) + 1;
  const b58 = new Uint8Array(size);
  for (let i = leadingZeros; i < bytes.length; i++) {
    let carry = bytes[i];
    for (let j = size - 1; j >= 0; j--) {
      carry += 256 * b58[j];
      b58[j] = carry % 58;
      carry = Math.floor(carry / 58);
    }
  }
  let firstNonZero = 0;
  while (firstNonZero < size && b58[firstNonZero] === 0) firstNonZero++;
  let result = "1".repeat(leadingZeros);
  for (let i = firstNonZero; i < size; i++) result += BASE58_ALPHABET[b58[i]];
  return result;
}

/** True when `s` is Base58 for exactly 32 bytes. */
export function isPubkey(s) {
  if (typeof s !== "string" || s.length < 32 || s.length > 44) return false;
  try {
    return decodeBase58(s).length === 32;
  } catch {
    return false;
  }
}

/** Decode a serialized transaction string. Size caps are applied before decoding. */
export function decodeTxString(str, encoding = "base64") {
  if (typeof str !== "string" || str.length === 0) fail("transaction must be a non-empty string");
  let bytes;
  if (encoding === "base64") {
    if (str.length > 2800) fail("base64 transaction exceeds 2800 characters");
    if (str.length % 4 !== 0 || !/^[A-Za-z0-9+/]*={0,2}$/.test(str)) fail("transaction is not canonical base64");
    const bin = atob(str);
    bytes = Uint8Array.from(bin, (c) => c.charCodeAt(0));
  } else if (encoding === "base58") {
    if (str.length > 2800) fail("base58 transaction exceeds 2800 characters");
    bytes = decodeBase58(str);
  } else if (encoding === "hex") {
    if (str.length > 4096) fail("hex transaction exceeds 4096 characters");
    if (str.length % 2 !== 0 || !/^[0-9a-fA-F]*$/.test(str)) fail("transaction is not valid hex");
    bytes = Uint8Array.from(str.match(/../g) ?? [], (h) => parseInt(h, 16));
  } else {
    fail(`unsupported encoding "${encoding}" (use base64, base58 or hex)`);
  }
  if (bytes.length > MAX_TX_BYTES) fail(`transaction is ${bytes.length} bytes; limit is ${MAX_TX_BYTES}`);
  return bytes;
}

// ---------------------------------------------------------------------------
// compact-u16 and version dispatch (AgentGuard.WireFormat)
// ---------------------------------------------------------------------------

export function encodeCompactU16(n) {
  if (!Number.isInteger(n) || n < 0 || n > 65535) throw new RangeError("compact-u16 value out of range");
  if (n < 128) return [n];
  if (n < 16384) return [(n % 128) + 128, Math.floor(n / 128)];
  return [(n % 128) + 128, (Math.floor(n / 128) % 128) + 128, Math.floor(n / 16384)];
}

/** Mirrors `decodeCompactU16`: returns `[value, bytesConsumed]` or `null`. */
export function decodeCompactU16(bytes, offset = 0) {
  const b0 = bytes[offset];
  if (b0 === undefined) return null;
  if (b0 < 128) return [b0, 1];
  const b1 = bytes[offset + 1];
  if (b1 === undefined || b1 === 0) return null;
  if (b1 < 128) return [b0 - 128 + b1 * 128, 2];
  const b2 = bytes[offset + 2];
  if (b2 === undefined || b2 === 0 || b2 >= 4) return null;
  return [b0 - 128 + (b1 - 128) * 128 + b2 * 16384, 3];
}

/** Mirrors `parseMsgVersion`. */
export function parseMsgVersion(b0) {
  if (b0 < 128) return "legacy";
  if (b0 === 128) return "v0";
  return null;
}

// ---------------------------------------------------------------------------
// Transaction framing
// ---------------------------------------------------------------------------

function reader(bytes) {
  let pos = 0;
  return {
    get pos() {
      return pos;
    },
    u8(what) {
      if (pos >= bytes.length) fail(`truncated at ${what}`);
      return bytes[pos++];
    },
    take(n, what) {
      if (pos + n > bytes.length) fail(`truncated at ${what}`);
      const out = bytes.subarray(pos, pos + n);
      pos += n;
      return out;
    },
    len(what) {
      const r = decodeCompactU16(bytes, pos);
      if (!r) fail(`invalid or non-canonical compact-u16 at ${what}`);
      pos += r[1];
      return r[0];
    },
  };
}

/** Decode raw address-lookup-table account data (56-byte header, then packed 32-byte keys). */
export function decodeAddressLookupTable(data) {
  if (!(data instanceof Uint8Array)) fail("lookup table data must be bytes");
  if (data.length < ALT_META_SIZE) fail("lookup table account shorter than 56-byte header");
  const tag = data[0] | (data[1] << 8) | (data[2] << 16) | (data[3] << 24);
  if (tag !== 1) fail("account is not an initialized address lookup table");
  if ((data.length - ALT_META_SIZE) % 32 !== 0) fail("lookup table address area is not a multiple of 32 bytes");
  const out = [];
  for (let i = ALT_META_SIZE; i < data.length; i += 32) out.push(encodeBase58(data.subarray(i, i + 32)));
  return out;
}

/**
 * Decode a serialized legacy or v0 transaction.
 * `addressLookupTables` maps a table address to its full ordered address list (caller supplied).
 * Accounts behind a table that is not supplied resolve to `null` and `altResolved` is false.
 */
export function decodeSolanaTransaction(bytes, { addressLookupTables = {} } = {}) {
  if (!(bytes instanceof Uint8Array)) fail("transaction must be bytes");
  if (bytes.length > MAX_TX_BYTES) fail(`transaction exceeds ${MAX_TX_BYTES} bytes`);
  // A first byte with the high bit set would mean >= 128 signatures (> 8 KB), so within the size
  // cap it can only be the message-first framing used by version-1 transactions.
  if (bytes.length > 0 && bytes[0] >= 0x80) fail("unsupported transaction format (version 1 or later); only legacy and v0 are decoded");
  const r = reader(bytes);
  const signatureCount = r.len("signature count");
  const signatures = [];
  for (let i = 0; i < signatureCount; i++) signatures.push(r.take(64, "signatures"));

  const b0 = r.u8("message header");
  const version = parseMsgVersion(b0);
  if (version === null) fail("unsupported message version (only legacy and v0 are decoded)");
  // A legacy message has no prefix: its first byte is already num_required_signatures.
  const numRequiredSignatures = version === "legacy" ? b0 : r.u8("header");
  const numReadonlySigned = r.u8("header");
  const numReadonlyUnsigned = r.u8("header");

  const keyCount = r.len("account key count");
  const staticAccountKeys = [];
  for (let i = 0; i < keyCount; i++) staticAccountKeys.push(encodeBase58(r.take(32, "account keys")));
  const recentBlockhash = encodeBase58(r.take(32, "recent blockhash"));

  const ixCount = r.len("instruction count");
  const rawIxs = [];
  for (let i = 0; i < ixCount; i++) {
    const programIdIndex = r.u8("program id index");
    const nAcc = r.len("instruction account count");
    const accountIndexes = [...r.take(nAcc, "instruction accounts")];
    const nData = r.len("instruction data length");
    const data = r.take(nData, "instruction data");
    rawIxs.push({ programIdIndex, accountIndexes, data });
  }

  const addressTableLookups = [];
  if (version === "v0") {
    const nLookups = r.len("lookup count");
    for (let i = 0; i < nLookups; i++) {
      const accountKey = encodeBase58(r.take(32, "lookup table key"));
      const nW = r.len("writable index count");
      const writableIndexes = [...r.take(nW, "writable indexes")];
      const nR = r.len("readonly index count");
      const readonlyIndexes = [...r.take(nR, "readonly indexes")];
      if (nW + nR === 0) fail("lookup table entry loads no accounts");
      addressTableLookups.push({ accountKey, writableIndexes, readonlyIndexes });
    }
  }
  if (r.pos !== bytes.length) fail(`${bytes.length - r.pos} trailing bytes after message`);

  // Sanitize rules from Agave legacy.rs / v0/mod.rs / versioned/mod.rs
  if (signatureCount !== numRequiredSignatures) fail("signature count does not equal header numRequiredSignatures");
  if (numRequiredSignatures + numReadonlyUnsigned > keyCount) fail("header describes more accounts than the message has");
  if (numReadonlySigned >= numRequiredSignatures) fail("header leaves no writable fee payer");
  if (new Set(staticAccountKeys).size !== staticAccountKeys.length) fail("duplicate static account key");

  // Resolve v0 loaded keys: all writable lookups first, then all readonly lookups.
  let altResolved = true;
  const loadedWritable = [];
  const loadedReadonly = [];
  for (const l of addressTableLookups) {
    const table = Object.hasOwn(addressLookupTables, l.accountKey) ? addressLookupTables[l.accountKey] : null;
    if (!table) altResolved = false;
    const pick = (idx) => {
      if (!table) return null;
      if (idx >= table.length) fail(`lookup index ${idx} out of range for supplied table ${l.accountKey}`);
      return table[idx];
    };
    for (const idx of l.writableIndexes) loadedWritable.push(pick(idx));
    for (const idx of l.readonlyIndexes) loadedReadonly.push(pick(idx));
  }
  const accountKeys = [...staticAccountKeys, ...loadedWritable, ...loadedReadonly];
  if (accountKeys.length > 256) fail("more than 256 account keys");
  const resolved = accountKeys.filter((k) => k !== null);
  if (new Set(resolved).size !== resolved.length) fail("duplicate account key after lookup resolution");

  const instructions = rawIxs.map((ix, index) => {
    // v0 rejects program ids from lookup tables; both versions reject the fee payer as program.
    if (ix.programIdIndex === 0 || ix.programIdIndex >= keyCount) fail(`instruction ${index} has an invalid program id index`);
    for (const a of ix.accountIndexes) {
      if (a >= accountKeys.length) fail(`instruction ${index} references account index ${a} out of range`);
    }
    return {
      index,
      programIdIndex: ix.programIdIndex,
      programId: staticAccountKeys[ix.programIdIndex],
      accountIndexes: ix.accountIndexes,
      accounts: ix.accountIndexes.map((a) => accountKeys[a]),
      data: ix.data,
    };
  });

  return {
    version,
    signatureCount,
    signatures: signatures.map((s) => encodeBase58(s)),
    header: { numRequiredSignatures, numReadonlySignedAccounts: numReadonlySigned, numReadonlyUnsignedAccounts: numReadonlyUnsigned },
    staticAccountKeys,
    recentBlockhash,
    instructions,
    addressTableLookups,
    loadedAddresses: { writable: loadedWritable, readonly: loadedReadonly },
    accountKeys,
    altResolved,
  };
}

// ---------------------------------------------------------------------------
// Instruction classification (kinds match AgentGuard.Firewall.IxKind)
// ---------------------------------------------------------------------------
//
// Every supported layout checks its minimum data length (including variable seeds, vectors and
// option tags) and its required account count. Anything shorter, any unknown tag and any bad
// option tag is `unknownDiscriminant`, which always blocks. Longer data is accepted: these
// programs ignore trailing bytes, or fail the transaction on-chain if they do not.

export const NATIVE_MINTS = new Set([
  "So11111111111111111111111111111111111111112", // https://github.com/solana-program/token/blob/main/interface/src/native_mint.rs
  "9pan9bMn5HatX4EJdBwg9VgCa7Uz5HL8N1m5D3NdXejP", // https://github.com/solana-program/token-2022/blob/main/interface/src/native_mint.rs
]);

function u32le(d, o) {
  return o + 4 <= d.length ? (d[o] | (d[o + 1] << 8) | (d[o + 2] << 16) | (d[o + 3] << 24)) >>> 0 : null;
}

function u64le(d, o) {
  if (o + 8 > d.length) return null;
  let v = 0n;
  for (let i = 7; i >= 0; i--) v = (v << 8n) | BigInt(d[o + i]);
  return v;
}

/** bincode `String` / `Vec<u8>` length at `o` (u64 LE). Seeds are capped at 32 bytes. */
function vecLen(d, o, max = 1024) {
  const n = u64le(d, o);
  return n === null || n > BigInt(max) ? null : Number(n);
}

/** Length of consecutive 1-byte-tagged options (bincode `Option` / token `COption`), or null. */
function optionsLen(d, o, sizes) {
  let pos = o;
  for (const size of sizes) {
    if (pos >= d.length) return null;
    const tag = d[pos];
    if (tag === 0) pos += 1;
    else if (tag === 1) pos += 1 + size;
    else return null;
  }
  return pos;
}

const SEED_AT = (o, before, after) => (d) => {
  const n = vecLen(d, o, 32);
  return n === null ? null : before + n + after;
};

// Each entry: [kind, minDataLen (number or fn(data) -> number|null), minAccounts]
// System program, bincode u32 LE tag.
// https://github.com/anza-xyz/solana-sdk/blob/master/system-interface/src/instruction.rs
const SYSTEM = [
  ["createAccount", 52, 2], // { lamports, space, owner }        0 funder, 1 new
  ["assign", 36, 1], // { owner }
  ["transfer", 12, 2], // { lamports }                           0 funder, 1 recipient
  ["createAccountWithSeed", SEED_AT(36, 44, 48), 2], // { base, seed, lamports, space, owner }
  ["advanceNonce", 4, 3],
  ["withdrawNonce", 12, 5], // (u64)                             0 nonce, 1 recipient, 4 authority
  ["initializeNonce", 36, 3], // (authority)
  ["authorizeNonce", 36, 2], // (new authority)
  ["allocate", 12, 1], // { space }
  ["allocateWithSeed", SEED_AT(36, 44, 40), 2], // { base, seed, space, owner }: also assigns the owner
  ["assignWithSeed", SEED_AT(36, 44, 32), 2], // { base, seed, owner }
  ["transferWithSeed", SEED_AT(12, 20, 32), 3], // { lamports, from_seed, from_owner } 0 funder, 1 base
  ["upgradeNonce", 4, 1],
  ["createAccountAllowPrefund", 52, 1], // { lamports, space, owner } 0 new, 1 funder (if lamports > 0)
];

// Loader-v3, bincode u32 LE tag.
// https://github.com/anza-xyz/solana-sdk/blob/master/loader-v3-interface/src/instruction.rs
const LOADER = [
  ["loaderInitializeBuffer", 4, 1],
  ["loaderWrite", (d) => { const n = vecLen(d, 8, 2048); return n === null ? null : 16 + n; }, 2],
  ["loaderDeploy", 12, 8], // { max_data_len }   0 payer, 1 ProgramData, 3 buffer, 7 authority
  ["programUpgrade", 4, 7], // 0 ProgramData, 1 program, 2 buffer, 3 spill, 6 authority
  ["loaderSetAuthority", 4, 2],
  ["loaderClose", 4, 2], // 0 closed account, 1 recipient, 2 authority (optional)
  ["loaderExtend", 8, 2], // { additional_bytes } 3 payer (optional)
  ["loaderSetAuthorityChecked", 4, 3],
];

// Stake program, bincode u32 LE tag. Account counts are the current interface's minimums.
// https://github.com/solana-program/stake/blob/main/interface/src/instruction.rs
const STAKE = [
  ["stakeInitialize", 116, 1], // (Authorized, Lockup)
  ["stakeAuthorize", 40, 2], // (Pubkey, StakeAuthorize)
  ["stakeOther", 4, 3], // DelegateStake
  ["stakeSplit", 12, 3], // (u64)
  ["stakeWithdraw", 12, 3], // (u64)
  ["stakeOther", 4, 2], // Deactivate
  ["stakeSetLockup", (d) => optionsLen(d, 4, [8, 8, 32]), 2], // LockupArgs: can replace the custodian
  ["stakeMerge", 4, 3], // 1 is drained into 0
  ["stakeAuthorize", SEED_AT(40, 48, 32), 2], // AuthorizeWithSeed { new, role, seed, owner }
  ["stakeInitialize", 4, 3], // InitializeChecked
  ["stakeAuthorize", 8, 3], // AuthorizeChecked(StakeAuthorize)
  ["stakeAuthorize", SEED_AT(8, 16, 32), 3], // AuthorizeCheckedWithSeed { role, seed, owner }
  ["stakeSetLockup", (d) => optionsLen(d, 4, [8, 8]), 2], // SetLockupChecked: account 2 is the new custodian
  ["stakeOther", 4, 0], // GetMinimumDelegation
  ["stakeOther", 4, 3], // DeactivateDelinquent
  ["stakeOther", 4, 4], // Redelegate (deprecated)
  ["stakeMove", 12, 3], // MoveStake(u64)
  ["stakeMove", 12, 3], // MoveLamports(u64)
];

// SPL Token / Token-2022, u8 tag. Both dispatch on the first byte alone.
// https://github.com/solana-program/token/blob/main/interface/src/instruction.rs  (0..24, 38, 45, 255)
// https://github.com/solana-program/token-2022/blob/main/interface/src/instruction.rs (0..46, 255)
// https://github.com/solana-program/token-2022/blob/main/program/src/processor.rs (bytes that are
//   not token tags fall through to the token-metadata / token-group interfaces)
const MINT_LAYOUT = (d) => optionsLen(d, 34, [32]); // decimals, mint authority, COption freeze authority
const TOKEN = {
  0: ["tokenInitMint", MINT_LAYOUT, 2],
  1: ["tokenInitAccount", 1, 4],
  2: ["tokenInitMultisig", 2, 3],
  3: ["tokenTransfer", 9, 3],
  4: ["tokenApprove", 9, 3],
  5: ["tokenRevoke", 1, 2],
  6: ["tokenSetAuthority", (d) => optionsLen(d, 2, [32]), 2],
  7: ["tokenOther", 9, 3], // MintTo
  8: ["tokenBurn", 9, 3],
  9: ["tokenCloseAccount", 1, 3],
  10: ["tokenOther", 1, 3], // FreezeAccount
  11: ["tokenOther", 1, 3], // ThawAccount
  12: ["tokenTransfer", 10, 4], // TransferChecked
  13: ["tokenApprove", 10, 4], // ApproveChecked
  14: ["tokenOther", 10, 3], // MintToChecked
  15: ["tokenBurn", 10, 3], // BurnChecked
  16: ["tokenInitAccount", 33, 3], // InitializeAccount2
  17: ["tokenOther", 1, 1], // SyncNative
  18: ["tokenInitAccount", 33, 2], // InitializeAccount3
  19: ["tokenInitMultisig", 2, 2], // InitializeMultisig2
  20: ["tokenInitMint", MINT_LAYOUT, 1], // InitializeMint2
  21: ["tokenOther", 1, 1], // GetAccountDataSize
  22: ["tokenOther", 1, 1], // InitializeImmutableOwner
  23: ["tokenOther", 9, 1], // AmountToUiAmount
  24: ["tokenOther", 1, 1], // UiAmountToAmount
  38: ["tokenLamportWithdraw", 1, 3], // WithdrawExcessLamports
  45: ["tokenLamportWithdraw", (d) => optionsLen(d, 1, [8]), 3], // UnwrapLamports(COption<u64>)
};
const TOKEN_2022_ONLY = {
  25: ["tokenAuthorityInit", (d) => optionsLen(d, 1, [32]), 1], // InitializeMintCloseAuthority
  29: ["tokenReallocate", (d) => ((d.length - 1) % 2 === 0 ? 1 : null), 4], // 0 account, 1 payer, 3 owner
  31: ["tokenCreateNativeMint", 1, 3], // 0 funder
  32: ["tokenOther", 1, 1], // InitializeNonTransferableMint
  35: ["tokenAuthorityInit", 33, 1], // InitializePermanentDelegate
};
// Extension families (26..28, 30, 33, 34, 36, 37, 39..44, 46) carry a sub-instruction byte. Only
// TransferFee TransferCheckedWithFee (26, 1) is decoded: [26, 1, amount u64, decimals u8, fee u64],
// accounts 0 source, 1 mint, 2 destination, 3 authority. Every other sub-instruction is unknown.
// https://github.com/solana-program/token-2022/blob/main/interface/src/extension/transfer_fee/instruction.rs
const TRANSFER_CHECKED_WITH_FEE = ["tokenTransfer", 19, 4];

// https://github.com/anza-xyz/solana-sdk/blob/master/compute-budget-interface/src/lib.rs (0 is reserved `Unused`)
const COMPUTE_BUDGET = { 1: ["computeBudget", 5, 0], 2: ["computeBudget", 5, 0], 3: ["computeBudget", 9, 0], 4: ["computeBudget", 5, 0] };

export const DEBIT_KINDS = new Set([
  "createAccount", "transfer", "createAccountWithSeed", "withdrawNonce", "transferWithSeed",
  "createAccountAllowPrefund", "loaderDeploy", "programUpgrade", "loaderClose", "loaderExtend", "stakeWithdraw",
  "stakeSplit", "stakeMerge", "stakeMove", "tokenTransfer", "tokenCloseAccount",
  "tokenLamportWithdraw", "tokenReallocate", "tokenCreateNativeMint",
]);
export const AUTHORITY_KINDS = new Set([
  "assign", "authorizeNonce", "allocateWithSeed", "assignWithSeed", "createAccountAllowPrefund", "loaderSetAuthority",
  "loaderSetAuthorityChecked", "stakeAuthorize", "stakeSetLockup", "stakeSplit", "tokenSetAuthority",
]);
export const AUTHORITY_INIT_KINDS = new Set([
  "initializeNonce", "loaderInitializeBuffer", "loaderDeploy", "stakeInitialize", "tokenInitMint",
  "tokenInitAccount", "tokenInitMultisig", "tokenAuthorityInit",
]);
export const UPGRADE_KINDS = new Set(["programUpgrade"]);
export const CLOSE_KINDS = new Set(["loaderClose", "tokenCloseAccount", "tokenLamportWithdraw", "stakeMerge"]);

/**
 * Where a debit comes from and how much. `src` is the debited account index, `ctrl` the
 * controlling accounts (authorities, multisig signers, seed bases), `amount(data, accounts)` the
 * lamports (BigInt) or null when it depends on on-chain state.
 */
const after = (n) => (accounts) => accounts.slice(n);
const DEBITS = {
  createAccount: { src: 0, amount: (d) => u64le(d, 4) },
  transfer: { src: 0, amount: (d) => u64le(d, 4) },
  createAccountWithSeed: { src: 0, ctrl: (a) => a.slice(2, 3), amount: (d) => u64le(d, 44 + vecLen(d, 36, 32)) },
  transferWithSeed: { src: 0, ctrl: (a) => a.slice(1, 2), amount: (d) => u64le(d, 4) },
  // AllowPrefund assigns an owner to account 0 whatever it already holds: its prior balance plus
  // any funding from account 1 is at stake, so the amount always needs a caller bound.
  createAccountAllowPrefund: {
    src: (d) => (u64le(d, 4) > 0n ? 1 : 0),
    ctrl: (a, d) => (u64le(d, 4) > 0n ? [a[0]] : []),
    amount: () => null,
    needs: (a) => `the prior balance of ${a[0]}, whose owner is reassigned, plus any funding (the funding alone only if it is known to hold nothing)`,
  },
  withdrawNonce: { src: 0, ctrl: (a) => a.slice(4, 5), amount: (d) => u64le(d, 4) },
  // Deploy drains the buffer into the payer, then the payer funds ProgramData rent.
  loaderDeploy: { src: 0, ctrl: (a) => [a[3], a[7]], amount: () => null, needs: (a) => `ProgramData rent paid by ${a[0]} and the balance of buffer ${a[3]}` },
  // Upgrade drains the buffer and spills ProgramData lamports above rent to the spill account.
  programUpgrade: { src: 2, ctrl: (a) => [a[0], a[6]], amount: () => null, needs: (a) => `the balance of buffer ${a[2]} and lamports spilled from ProgramData ${a[0]}` },
  loaderClose: { src: 0, ctrl: (a) => a.slice(2, 3), amount: () => null }, // whole balance to recipient
  loaderExtend: { src: (d, a) => (a.length >= 4 ? 3 : 0), amount: (d, a) => (a.length >= 4 ? null : 0n) }, // payer funds rent
  stakeWithdraw: { src: 0, ctrl: after(2), amount: (d) => u64le(d, 4) },
  // Split also hands the source's authorities to destination 1, which may already hold lamports;
  // the firewall voids the amount (needs debitBounds) when that destination is tracked.
  stakeSplit: { src: 0, ctrl: (a) => [a[1], ...a.slice(2)], amount: (d) => u64le(d, 4) },
  stakeMerge: { src: 1, ctrl: after(2), amount: () => null }, // source stake account is drained
  stakeMove: { src: 0, ctrl: after(2), amount: (d) => u64le(d, 4) },
  // Native-mint token accounts hold real lamports. Transfer (3) names no mint, so its amount is
  // always counted as lamports (worst case). TransferChecked (12) and TransferCheckedWithFee
  // (26, 1) name the mint: a resolved non-native mint moves no lamports, so they are the
  // stateless route. Either native mint counts on either program (conservative). Token units are
  // capped per mint by a separate JS check in firewall.mjs (tokenOutflow), not here.
  tokenTransfer: {
    src: 0,
    ctrl: (a, d) => a.slice(d[0] === 3 ? 2 : 3),
    amount: (d, a) => (d[0] !== 3 && a[1] !== null && !NATIVE_MINTS.has(a[1]) ? 0n : u64le(d, d[0] === 26 ? 2 : 1)),
  },
  tokenCloseAccount: { src: 0, ctrl: after(2), amount: () => null }, // whole balance to destination
  tokenLamportWithdraw: { src: 0, ctrl: after(2), amount: (d) => (d[0] === 45 && d[1] === 1 ? u64le(d, 2) : null) },
  tokenReallocate: { src: 1, ctrl: after(3), amount: () => null }, // payer funds rent for the new size
  tokenCreateNativeMint: { src: 0, amount: () => null }, // funder pays the native mint's rent
};

/**
 * Classify one top-level instruction. Returns `{ kind, source, controllers, lamports, detail }`.
 * `source` is the debited account for debit kinds (null if behind an unresolved lookup table),
 * `lamports` a BigInt or null when the amount depends on on-chain state.
 */
export function classifyInstruction({ programId, accounts, data }) {
  const out = (kind, extra = {}) => ({ kind, source: null, controllers: [], lamports: 0n, detail: {}, ...extra });
  const unknown = (reason) => out("unknownDiscriminant", { detail: { reason } });

  let entry;
  let tag;
  if (programId === SYSTEM_PROGRAM_ID || programId === BPF_LOADER_UPGRADEABLE_ID || programId === STAKE_PROGRAM_ID) {
    tag = u32le(data, 0);
    const table = programId === SYSTEM_PROGRAM_ID ? SYSTEM : programId === STAKE_PROGRAM_ID ? STAKE : LOADER;
    entry = tag === null ? undefined : table[tag];
  } else if (programId === TOKEN_PROGRAM_ID || programId === TOKEN_2022_PROGRAM_ID) {
    tag = data[0];
    entry = TOKEN[tag] ?? (programId === TOKEN_2022_PROGRAM_ID ? TOKEN_2022_ONLY[tag] : undefined);
    if (programId === TOKEN_2022_PROGRAM_ID && tag === 26 && data[1] === 1) entry = TRANSFER_CHECKED_WITH_FEE;
    if (!entry && tag === 255) return unknown("token Batch hides its inner instructions");
  } else if (programId === COMPUTE_BUDGET_PROGRAM_ID) {
    tag = data[0];
    entry = COMPUTE_BUDGET[tag];
  } else {
    return out("opaqueProgram");
  }
  if (!entry) return unknown(`discriminant ${tag ?? "(missing)"} not recognised for ${programId}`);

  const [kind, minLen, minAccounts] = entry;
  const need = typeof minLen === "function" ? minLen(data) : minLen;
  if (need === null || data.length < need) return unknown(`malformed ${kind} data (${data.length} bytes)`);
  let requiredAccounts = minAccounts;
  if (kind === "createAccountAllowPrefund" && u64le(data, 4) > 0n) requiredAccounts = 2;
  if (accounts.length < requiredAccounts) return unknown(`${kind} needs ${requiredAccounts} accounts, got ${accounts.length}`);

  const detail = {};
  if (kind.startsWith("token") && data.length >= 9 && [3, 4, 7, 8, 12, 13, 14, 15].includes(tag)) detail.amount = u64le(data, 1).toString();
  if (tag === 6 && kind === "tokenSetAuthority") detail.authorityType = data[1];
  if (tag === 26 && kind === "tokenTransfer") detail.amount = u64le(data, 2).toString();
  // The firewall prices the fee from these: SetComputeUnitLimit (2, u32) and SetComputeUnitPrice (3, u64 micro-lamports).
  if (kind === "computeBudget" && tag === 2) detail.unitLimit = u32le(data, 1);
  if (kind === "computeBudget" && tag === 3) detail.microLamportsPerUnit = u64le(data, 1).toString();
  // New account, owner and whether the funder pays the full rent-exempt minimum for its size
  // ((128 + space) * 3480 * 2 lamports), so the firewall can recognise InitializeAccount on it.
  // Never set for CreateAccountAllowPrefund: that account may already exist with a balance.
  if (kind === "createAccount" || kind === "createAccountWithSeed") {
    const o = kind === "createAccount" ? 4 : 44 + vecLen(data, 36, 32);
    detail.created = {
      account: accounts[1],
      owner: encodeBase58(data.subarray(o + 16, o + 48)),
      fundsRent: u64le(data, o) >= (128n + u64le(data, o + 8)) * 6960n,
    };
  }

  const debit = DEBITS[kind];
  if (!debit) return out(kind, { detail });
  const srcIdx = typeof debit.src === "function" ? debit.src(data, accounts) : debit.src;
  const controllers = (debit.ctrl ? debit.ctrl(accounts, data) : []).filter((a) => a !== null && a !== accounts[srcIdx]);
  const lamports = debit.amount(data, accounts);
  if (lamports === null) {
    const what = debit.needs ? debit.needs(accounts) : `the lamports account ${accounts[srcIdx] ?? `#${srcIdx}`} can lose`;
    detail.amountDependsOn = `${what}; pass debitBounds`;
  }
  return out(kind, { source: accounts[srcIdx], controllers, lamports, detail });
}
