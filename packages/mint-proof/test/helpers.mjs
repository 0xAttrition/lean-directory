// Shared test builders for @leansvm/mint-proof.
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, readFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { join, delimiter } from 'node:path';
import { BONDING_CURVE_DISCRIMINATOR, FEE_SHARING_DISCRIMINATOR } from '../src/index.mjs';

export const ELAN_BIN = join(homedir(), '.elan', 'bin');
export const LEAN_BIN = existsSync(join(ELAN_BIN, 'lean.exe')) ? join(ELAN_BIN, 'lean.exe') : 'lean';
export const LAKE_BIN = existsSync(join(ELAN_BIN, 'lake.exe')) ? join(ELAN_BIN, 'lake.exe') : 'lake';
export const PKG_DIR = join(import.meta.dirname, '..');
export const LEAN_ENV = { ...process.env, PATH: `${ELAN_BIN}${delimiter}${process.env.PATH ?? ''}` };

export function loadFixture(name) {
  return JSON.parse(readFileSync(join(import.meta.dirname, 'fixtures', name), 'utf8'));
}

export function buildSyntheticMint({
  size = 82,
  mintAuthorityOption = 0,
  mintAuthorityFill = 0,
  supply = 1_000_000_000n,
  decimals = 6,
  isInitialized = 1,
  freezeAuthorityOption = 0,
  freezeAuthorityFill = 0
} = {}) {
  const buf = new Uint8Array(size);
  const view = new DataView(buf.buffer);
  view.setUint32(0, mintAuthorityOption, true);
  buf.fill(mintAuthorityFill, 4, 36);
  view.setBigUint64(36, supply, true);
  buf[44] = decimals;
  buf[45] = isInitialized;
  view.setUint32(46, freezeAuthorityOption, true);
  buf.fill(freezeAuthorityFill, 50, 82);
  return buf;
}

export function buildToken2022MintWithTlv({
  mintOptions = {},
  accountType = 1,
  entries = [],
  trailingZeroPad = 0,
  rawTlvTail = null
} = {}) {
  let tlvLen = 0;
  if (rawTlvTail) {
    tlvLen = rawTlvTail.length;
  } else {
    for (const entry of entries) {
      tlvLen += 4 + (entry.payload?.length ?? entry.declaredLength ?? 0);
    }
    tlvLen += trailingZeroPad;
  }

  const buf = buildSyntheticMint({ ...mintOptions, size: 166 + tlvLen });
  buf[165] = accountType;
  if (rawTlvTail) {
    buf.set(rawTlvTail, 166);
    return buf;
  }

  const view = new DataView(buf.buffer);
  let off = 166;
  for (const entry of entries) {
    const payload = entry.payload ?? new Uint8Array(entry.declaredLength ?? 0);
    view.setUint16(off, entry.type, true);
    view.setUint16(off + 2, entry.declaredLength ?? payload.length, true);
    buf.set(payload, off + 4);
    off += 4 + payload.length;
  }
  return buf;
}

/** 108-byte TransferFeeConfig payload. Authorities given as fill bytes (0 = revoked). */
export function buildTransferFeePayload({
  configAuthorityFill = 0,
  withdrawAuthorityFill = 0,
  withheld = 0n,
  older = { epoch: 0n, maximumFee: 0n, bps: 0 },
  newer = { epoch: 0n, maximumFee: 0n, bps: 0 }
} = {}) {
  const buf = new Uint8Array(108);
  const view = new DataView(buf.buffer);
  buf.fill(configAuthorityFill, 0, 32);
  buf.fill(withdrawAuthorityFill, 32, 64);
  view.setBigUint64(64, withheld, true);
  for (const [off, f] of [[72, older], [90, newer]]) {
    view.setBigUint64(off, BigInt(f.epoch), true);
    view.setBigUint64(off + 8, BigInt(f.maximumFee), true);
    view.setUint16(off + 16, f.bps, true);
  }
  return buf;
}

export function buildSyntheticBondingCurve({
  discriminator = BONDING_CURVE_DISCRIMINATOR,
  virtualTokenReserves = 1_073_000_000_000_000n,
  virtualSolReserves = 30_000_000_000n,
  realTokenReserves = 793_100_000_000_000n,
  realSolReserves = 0n,
  tokenTotalSupply = 1_000_000_000_000_000n,
  complete = 0,
  creatorFill = 0x42,
  size = 81
} = {}) {
  const buf = new Uint8Array(size);
  const view = new DataView(buf.buffer);
  for (let i = 0; i < Math.min(8, discriminator.length, buf.length); i++) {
    buf[i] = discriminator[i];
  }
  if (buf.length >= 16) view.setBigUint64(8, virtualTokenReserves, true);
  if (buf.length >= 24) view.setBigUint64(16, virtualSolReserves, true);
  if (buf.length >= 32) view.setBigUint64(24, realTokenReserves, true);
  if (buf.length >= 40) view.setBigUint64(32, realSolReserves, true);
  if (buf.length >= 48) view.setBigUint64(40, tokenTotalSupply, true);
  if (buf.length >= 49) buf[48] = complete;
  if (buf.length >= 81) buf.fill(creatorFill, 49, 81);
  return buf;
}

/** pump.fun SharingConfig bytes. `mintBytes` (32) overrides `mintFill`. */
export function buildSyntheticFeeConfig({
  discriminator = FEE_SHARING_DISCRIMINATOR,
  active = 1,
  mintFill = 0x11,
  mintBytes = null,
  adminFill = 0x22,
  adminRevoked = 1,
  shareholders = [
    { fill: 0xaa, bps: 7000 },
    { fill: 0xbb, bps: 3000 }
  ],
  declaredCount = null,
  truncateBytes = 0
} = {}) {
  const count = declaredCount ?? shareholders.length;
  const fullLen = 80 + shareholders.length * 34;
  const buf = new Uint8Array(Math.max(0, fullLen - truncateBytes));
  const view = new DataView(buf.buffer);

  for (let i = 0; i < Math.min(8, discriminator.length, buf.length); i++) {
    buf[i] = discriminator[i];
  }
  if (buf.length > 10) buf[10] = active;
  if (buf.length >= 43) {
    if (mintBytes) buf.set(mintBytes, 11);
    else buf.fill(mintFill, 11, 43);
  }
  if (buf.length >= 75) buf.fill(adminFill, 43, 75);
  if (buf.length > 75) buf[75] = adminRevoked;
  if (buf.length >= 80) view.setUint32(76, count, true);

  for (let i = 0; i < shareholders.length; i++) {
    const off = 80 + i * 34;
    if (off + 34 > buf.length) break;
    buf.fill(shareholders[i].fill, off, off + 32);
    view.setUint16(off + 32, shareholders[i].bps, true);
  }
  return buf;
}

/** RPC account value as returned by getMultipleAccounts (base64). */
export function rpcAccount(bytes, owner) {
  return { data: [Buffer.from(bytes).toString('base64'), 'base64'], owner, lamports: 1_000_000, executable: false };
}

/**
 * Mock JSON-RPC endpoint answering getMultipleAccounts (from `accounts`) and getEpochInfo.
 * Records every call in `mock.calls`. `status` forces an HTTP status (e.g. 429).
 */
export function makeRpcMock(accounts = {}, { slot = 480_000_000, epoch = 900, status = 200 } = {}) {
  const calls = [];
  const mock = async (_url, init) => {
    const body = JSON.parse(init.body);
    calls.push(body);
    let result;
    if (body.method === 'getMultipleAccounts') {
      result = { context: { slot }, value: body.params[0].map((a) => accounts[a] ?? null) };
    } else if (body.method === 'getEpochInfo') {
      result = { epoch, absoluteSlot: slot };
    } else {
      throw new Error(`unexpected RPC method ${body.method}`);
    }
    return {
      ok: status >= 200 && status < 300,
      status,
      async json() {
        return { jsonrpc: '2.0', id: body.id, result };
      }
    };
  };
  mock.calls = calls;
  return mock;
}

export function assertLeanKernelCompiles(label, source) {
  assert.equal(/\bsorry\b/.test(source), false, `${label} must not contain sorry`);
  assert.equal(/\baxiom\b/.test(source), false, `${label} must not contain axiom`);
  const proc = spawnSync(LEAN_BIN, ['--stdin'], { input: source, encoding: 'utf8', env: LEAN_ENV });
  assert.equal(
    proc.status,
    0,
    `lean failed on ${label} (status=${proc.status}):\nSTDOUT:\n${proc.stdout}\nSTDERR:\n${proc.stderr}`
  );
  assert.equal(proc.stderr.trim(), '', `lean emitted stderr on ${label}: ${proc.stderr}`);
}

/** Simple deterministic xorshift32 PRNG for reproducible fuzz tests. */
export function makePrng(seed) {
  let state = seed >>> 0;
  return () => {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    return state >>> 0;
  };
}
