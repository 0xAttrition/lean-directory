import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir, homedir } from 'node:os';
import { join, delimiter } from 'node:path';
import {
  BONDING_CURVE_DISCRIMINATOR,
  BPS_DENOMINATOR,
  FEE_SHARING_DISCRIMINATOR,
  MAX_SHAREHOLDERS,
  PRESET_MINTS,
  SPL_TOKEN_PROGRAM_ID,
  TOKEN_2022_PROGRAM_ID,
  decodeBase58,
  decodeBase64,
  decodeBondingCurve,
  decodeFeeSharingConfig,
  decodeMintAccount,
  encodeBase58,
  generateLeanProof,
  inspectLiveMint,
  isValidSolanaAddress,
  scanToken2022Extensions
} from '../src/index.mjs';

const ELAN_BIN = join(homedir(), '.elan', 'bin');
const LEAN_BIN = existsSync(join(ELAN_BIN, 'lean.exe')) ? join(ELAN_BIN, 'lean.exe') : 'lean';

const PKG_DIR = join(import.meta.dirname, '..');

function buildSyntheticMint({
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

function buildToken2022MintWithTlv({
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

  const totalSize = 166 + tlvLen;
  const buf = buildSyntheticMint({ ...mintOptions, size: totalSize });
  buf[165] = accountType;

  if (rawTlvTail) {
    buf.set(rawTlvTail, 166);
    return buf;
  }

  const view = new DataView(buf.buffer);
  let off = 166;
  for (const entry of entries) {
    const payload = entry.payload ?? new Uint8Array(entry.declaredLength ?? 0);
    const declaredLength = entry.declaredLength ?? payload.length;
    view.setUint16(off, entry.type, true);
    view.setUint16(off + 2, declaredLength, true);
    buf.set(payload, off + 4);
    off += 4 + payload.length;
  }
  return buf;
}

function buildSyntheticBondingCurve({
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

function buildSyntheticFeeConfig({
  discriminator = FEE_SHARING_DISCRIMINATOR,
  active = 1,
  mintFill = 0x11,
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
  if (buf.length >= 43) buf.fill(mintFill, 11, 43);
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

function makeMockFetch(accountsByAddress, slot = 480000000) {
  return async (_url, init) => {
    const body = JSON.parse(init.body);
    const address = body.params[0];
    const value = accountsByAddress[address] ?? null;
    return {
      ok: true,
      status: 200,
      async json() {
        return {
          jsonrpc: '2.0',
          id: body.id,
          result: {
            context: { slot },
            value
          }
        };
      }
    };
  };
}

function assertLeanKernelCompiles(label, source) {
  assert.equal(/\bsorry\b/.test(source), false, `${label} must not contain sorry`);
  assert.equal(/\baxiom\b/.test(source), false, `${label} must not contain axiom`);

  const proc = spawnSync(LEAN_BIN, ['--stdin'], {
    input: source,
    encoding: 'utf8',
    env: {
      ...process.env,
      PATH: `${ELAN_BIN}${delimiter}${process.env.PATH ?? ''}`
    }
  });

  assert.equal(
    proc.status,
    0,
    `lean.exe failed on ${label} (status=${proc.status}):\nSTDOUT:\n${proc.stdout}\nSTDERR:\n${proc.stderr}`
  );
  assert.equal(proc.stderr.trim(), '', `lean.exe emitted stderr on ${label}: ${proc.stderr}`);
}

/** Simple deterministic xorshift32 PRNG for reproducible fuzz tests. */
function makePrng(seed) {
  let state = seed >>> 0;
  return () => {
    state ^= state << 13;
    state ^= state >>> 17;
    state ^= state << 5;
    return state >>> 0;
  };
}

test('1. Base58 encode/decode roundtrips Solana addresses and rejects invalid chars', () => {
  for (const preset of Object.values(PRESET_MINTS)) {
    const raw = decodeBase58(preset.mint);
    assert.equal(raw.length, 32);
    assert.equal(encodeBase58(raw), preset.mint);
    assert.equal(isValidSolanaAddress(preset.mint), true);
  }

  const allZeros = new Uint8Array(32);
  assert.equal(encodeBase58(allZeros), '1'.repeat(32));
  assert.deepEqual(decodeBase58('1'.repeat(32)), allZeros);

  assert.equal(isValidSolanaAddress('not-a-valid-0OIl-address'), false);
  assert.equal(isValidSolanaAddress(''), false);
  assert.throws(() => decodeBase58('0OIl'), /Invalid Base58/);
});

test('2. decodeMintAccount decodes all 4 verified mainnet presets accurately', () => {
  const usdc = decodeMintAccount(
    decodeBase64(PRESET_MINTS.EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v.dataBase64)
  );
  assert.equal(usdc.initialized, true);
  assert.equal(usdc.decimals, 6);
  assert.equal(usdc.mintAuthorityOption, 1);
  assert.equal(usdc.freezeAuthorityOption, 1);
  assert.equal(usdc.mintRevoked, false);
  assert.equal(usdc.freezeRevoked, false);
  assert.ok(BigInt(usdc.supply) > 0n);
  assert.equal(isValidSolanaAddress(usdc.mintAuthorityBase58), true);
  assert.equal(isValidSolanaAddress(usdc.freezeAuthorityBase58), true);

  for (const addr of [
    'DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263',
    'JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN',
    'EKpQGSJtjMFqKZ9KQanSqYXRcF8fBopzLHYxdM65zcjm'
  ]) {
    const decoded = decodeMintAccount(decodeBase64(PRESET_MINTS[addr].dataBase64));
    assert.equal(decoded.initialized, true);
    assert.equal(decoded.mintAuthorityOption, 0);
    assert.equal(decoded.freezeAuthorityOption, 0);
    assert.equal(decoded.mintRevoked, true);
    assert.equal(decoded.freezeRevoked, true);
    assert.equal(decoded.mintAuthorityBase58, null);
    assert.equal(decoded.freezeAuthorityBase58, null);
    assert.ok(BigInt(decoded.supply) > 0n);
  }
});

test('3. SPL Mint edge case: truncated buffers (<82 bytes) are rejected', () => {
  for (const len of [0, 1, 45, 81]) {
    assert.throws(() => decodeMintAccount(new Uint8Array(len)), /at least 82 bytes/);
  }
});

test('4. SPL Mint edge case: exact 82-byte layout with max u64 supply (2^64-1)', () => {
  const maxU64 = (1n << 64n) - 1n;
  const exact = buildSyntheticMint({
    size: 82,
    mintAuthorityOption: 0,
    freezeAuthorityOption: 0,
    supply: maxU64,
    decimals: 9,
    isInitialized: 1
  });
  const decoded = decodeMintAccount(exact);
  assert.equal(decoded.byteLength, 82);
  assert.equal(decoded.supply, '18446744073709551615');
  assert.equal(decoded.decimals, 9);
  assert.equal(decoded.initialized, true);
  assert.equal(decoded.mintRevoked, true);
  assert.equal(decoded.freezeRevoked, true);
});

test('5. SPL Mint edge case: active mint & freeze authorities vs revoked authorities', () => {
  const activeBoth = decodeMintAccount(
    buildSyntheticMint({
      mintAuthorityOption: 1,
      mintAuthorityFill: 0x33,
      freezeAuthorityOption: 1,
      freezeAuthorityFill: 0x77,
      isInitialized: 1
    })
  );
  assert.equal(activeBoth.mintRevoked, false);
  assert.equal(activeBoth.freezeRevoked, false);
  assert.equal(activeBoth.mintAuthorityHex, '33'.repeat(32));
  assert.equal(activeBoth.freezeAuthorityHex, '77'.repeat(32));
  assert.equal(isValidSolanaAddress(activeBoth.mintAuthorityBase58), true);
  assert.equal(isValidSolanaAddress(activeBoth.freezeAuthorityBase58), true);

  const mintRevokedOnly = decodeMintAccount(
    buildSyntheticMint({
      mintAuthorityOption: 0,
      freezeAuthorityOption: 1,
      freezeAuthorityFill: 0x99,
      isInitialized: 1
    })
  );
  assert.equal(mintRevokedOnly.mintRevoked, true);
  assert.equal(mintRevokedOnly.freezeRevoked, false);
  assert.equal(mintRevokedOnly.mintAuthorityBase58, null);
  assert.ok(mintRevokedOnly.freezeAuthorityBase58 !== null);
});

test('6. SPL Mint edge case: uninitialized mint and invalid COption / bool tags', () => {
  const uninit = decodeMintAccount(
    buildSyntheticMint({
      mintAuthorityOption: 0,
      freezeAuthorityOption: 0,
      supply: 0n,
      decimals: 0,
      isInitialized: 0
    })
  );
  assert.equal(uninit.initialized, false);
  assert.equal(uninit.mintRevoked, true);
  assert.equal(uninit.freezeRevoked, true);

  assert.throws(
    () => decodeMintAccount(buildSyntheticMint({ mintAuthorityOption: 2 })),
    /Invalid mintAuthorityOption/
  );
  assert.throws(
    () => decodeMintAccount(buildSyntheticMint({ freezeAuthorityOption: 7 })),
    /Invalid freezeAuthorityOption/
  );
  assert.throws(
    () => decodeMintAccount(buildSyntheticMint({ isInitialized: 2 })),
    /Invalid isInitialized/
  );
});

test('7. Token-2022 TLV scanner: accounts <=165B and clean Token-2022 with benign extensions', () => {
  const base82 = scanToken2022Extensions(buildSyntheticMint({ size: 82 }));
  assert.equal(base82.hasTlvArea, false);
  assert.equal(base82.safe, true);
  assert.equal(base82.malformed, false);
  assert.equal(base82.extensions.length, 0);

  const padded165 = scanToken2022Extensions(buildSyntheticMint({ size: 165 }));
  assert.equal(padded165.hasTlvArea, false);
  assert.equal(padded165.safe, true);

  const cleanTlv = buildToken2022MintWithTlv({
    entries: [
      { type: 18, payload: new Uint8Array(64) }, // MetadataPointer
      { type: 3, payload: new Uint8Array(32) } // MintCloseAuthority
    ],
    trailingZeroPad: 4
  });
  const scan = scanToken2022Extensions(cleanTlv);
  assert.equal(scan.hasTlvArea, true);
  assert.equal(scan.accountType, 1);
  assert.equal(scan.malformed, false);
  assert.equal(scan.safe, true);
  assert.equal(scan.dangerous.length, 0);
  assert.equal(scan.extensions.length, 2);
  assert.equal(scan.extensions[0].type, 18);
  assert.equal(scan.extensions[0].offset, 166);
  assert.equal(scan.extensions[0].length, 64);
  assert.equal(scan.extensions[1].type, 3);
  assert.equal(scan.extensions[1].offset, 234);
  assert.equal(scan.extensions[1].length, 32);
});

test('8. Token-2022 TLV scanner: flags Permanent Delegate (type 35 and TLV type 12) with exact offsets', () => {
  const withPerm35 = buildToken2022MintWithTlv({
    entries: [
      { type: 18, payload: new Uint8Array(16) }, // offset 166..185 (20 bytes)
      { type: 35, payload: new Uint8Array(32) } // offset 186..221 (36 bytes)
    ]
  });
  const scan35 = scanToken2022Extensions(withPerm35);
  assert.equal(scan35.malformed, false);
  assert.equal(scan35.safe, false);
  assert.equal(scan35.dangerous.length, 1);
  assert.equal(scan35.dangerous[0].type, 35);
  assert.equal(scan35.dangerous[0].label, 'Permanent Delegate');
  assert.equal(scan35.dangerous[0].offset, 186);
  assert.equal(scan35.dangerous[0].byteRange, '186..221');

  const withPerm12 = buildToken2022MintWithTlv({
    entries: [{ type: 12, payload: new Uint8Array(32) }]
  });
  const scan12 = scanToken2022Extensions(withPerm12);
  assert.equal(scan12.safe, false);
  assert.equal(scan12.dangerous.length, 1);
  assert.equal(scan12.dangerous[0].type, 12);
  assert.equal(scan12.dangerous[0].offset, 166);
});

test('9. Token-2022 TLV scanner: flags Transfer Fee (type 1) and Default Account State (type 6)', () => {
  const buf = buildToken2022MintWithTlv({
    entries: [
      { type: 1, payload: new Uint8Array(108) }, // TransferFeeConfig @ 166..277
      { type: 6, payload: new Uint8Array(1) } // DefaultAccountState @ 278..282
    ]
  });
  const scan = scanToken2022Extensions(buf);
  assert.equal(scan.malformed, false);
  assert.equal(scan.safe, false);
  assert.equal(scan.dangerous.length, 2);
  assert.equal(scan.dangerous[0].type, 1);
  assert.equal(scan.dangerous[0].label, 'Transfer Fee');
  assert.equal(scan.dangerous[0].offset, 166);
  assert.equal(scan.dangerous[1].type, 6);
  assert.equal(scan.dangerous[1].label, 'Default Account State');
  assert.equal(scan.dangerous[1].offset, 278);
});

test('10. Token-2022 TLV scanner: flags Transfer Hook (type 14) with exact byte offset', () => {
  const buf = buildToken2022MintWithTlv({
    entries: [{ type: 14, payload: new Uint8Array(64) }]
  });
  const scan = scanToken2022Extensions(buf);
  assert.equal(scan.malformed, false);
  assert.equal(scan.safe, false);
  assert.equal(scan.dangerous.length, 1);
  assert.equal(scan.dangerous[0].type, 14);
  assert.equal(scan.dangerous[0].label, 'Transfer Hook');
  assert.equal(scan.dangerous[0].offset, 166);
  assert.equal(scan.dangerous[0].byteRange, '166..233');
});

test('11. Token-2022 TLV scanner: catches malformed TLV truncated lengths and bad AccountType', () => {
  // Declared length = 40, actual remaining bytes = 4
  const truncatedPayload = buildToken2022MintWithTlv({
    rawTlvTail: Uint8Array.from([14, 0, 40, 0, 1, 2, 3, 4])
  });
  const scanPayload = scanToken2022Extensions(truncatedPayload);
  assert.equal(scanPayload.malformed, true);
  assert.equal(scanPayload.safe, false);
  assert.match(scanPayload.error, /Truncated Token-2022 TLV payload/);

  // Only 3 bytes in TLV tail (missing high byte of length)
  const truncatedLength = buildToken2022MintWithTlv({
    rawTlvTail: Uint8Array.from([1, 0, 8])
  });
  const scanLen = scanToken2022Extensions(truncatedLength);
  assert.equal(scanLen.malformed, true);
  assert.equal(scanLen.safe, false);
  assert.match(scanLen.error, /Truncated Token-2022 TLV length/);

  // Invalid AccountType byte (2 = Token Account instead of 1 = Mint)
  const wrongAccountType = buildToken2022MintWithTlv({
    accountType: 2,
    entries: [{ type: 18, payload: new Uint8Array(8) }]
  });
  const scanType = scanToken2022Extensions(wrongAccountType);
  assert.equal(scanType.malformed, true);
  assert.equal(scanType.safe, false);
  assert.match(scanType.error, /AccountType/);
});

test('12. Bonding curve decoder: decodes active pump.fun bonding curve with positive reserves', () => {
  const bytes = buildSyntheticBondingCurve({
    virtualTokenReserves: 1_073_000_000_000_000n,
    virtualSolReserves: 30_000_000_000n,
    realTokenReserves: 793_100_000_000_000n,
    realSolReserves: 5_000_000_000n,
    tokenTotalSupply: 1_000_000_000_000_000n,
    complete: 0,
    creatorFill: 0xab
  });
  const curve = decodeBondingCurve(bytes);
  assert.equal(curve.virtualTokenReserves, '1073000000000000');
  assert.equal(curve.virtualSolReserves, '30000000000');
  assert.equal(curve.realTokenReserves, '793100000000000');
  assert.equal(curve.realSolReserves, '5000000000');
  assert.equal(curve.tokenTotalSupply, '1000000000000000');
  assert.equal(curve.complete, false);
  assert.equal(curve.graduated, false);
  assert.equal(curve.hasActiveReserves, true);
  assert.equal(curve.validSupply, true);
  assert.equal(curve.safe, true);
  assert.equal(curve.creatorHex, 'ab'.repeat(32));
  assert.equal(isValidSolanaAddress(curve.creatorBase58), true);
  assert.equal(curve.byteLength, 81);
});

test('13. Bonding curve decoder: decodes graduated curve (complete = 1) with zero remaining real reserves', () => {
  const bytes = buildSyntheticBondingCurve({
    virtualTokenReserves: 279_900_000_000_000n,
    virtualSolReserves: 115_005_359_056n,
    realTokenReserves: 0n,
    realSolReserves: 85_005_359_056n,
    tokenTotalSupply: 1_000_000_000_000_000n,
    complete: 1,
    size: 82 // includes trailing mayhem byte
  });
  const curve = decodeBondingCurve(bytes);
  assert.equal(curve.complete, true);
  assert.equal(curve.graduated, true);
  assert.equal(curve.hasActiveReserves, false);
  assert.equal(curve.validSupply, true);
  assert.equal(curve.safe, true);
  assert.equal(curve.byteLength, 82);
});

test('14. Bonding curve decoder: rejects malformed length, bad discriminator, and invalid complete byte', () => {
  assert.throws(() => decodeBondingCurve(new Uint8Array(80)), /at least 81 bytes/);
  assert.throws(
    () => decodeBondingCurve(buildSyntheticBondingCurve({ discriminator: [0, 0, 0, 0, 0, 0, 0, 0] })),
    /Invalid BondingCurve discriminator/
  );
  assert.throws(
    () => decodeBondingCurve(buildSyntheticBondingCurve({ complete: 2 })),
    /Invalid BondingCurve complete byte/
  );
});

test('15. FeeSharingConfig edge cases: 0 shareholders and exact 10 shareholders (max cap)', () => {
  const zeroShares = decodeFeeSharingConfig(buildSyntheticFeeConfig({ shareholders: [] }));
  assert.equal(zeroShares.shareholders.length, 0);
  assert.equal(zeroShares.totalBps, 0);
  assert.equal(zeroShares.validSum, false);

  const tenSharesList = Array.from({ length: MAX_SHAREHOLDERS }, (_, i) => ({
    fill: i + 1,
    bps: 1000
  }));
  const tenShares = decodeFeeSharingConfig(
    buildSyntheticFeeConfig({
      active: 1,
      adminRevoked: 1,
      shareholders: tenSharesList
    })
  );
  assert.equal(tenShares.shareholders.length, 10);
  assert.equal(tenShares.totalBps, BPS_DENOMINATOR);
  assert.equal(tenShares.validSum, true);
  assert.equal(tenShares.adminRevoked, true);
});

test('16. FeeSharingConfig edge cases: >10 shareholders rejected', () => {
  const elevenShares = Array.from({ length: 11 }, (_, i) => ({
    fill: i + 1,
    bps: i < 10 ? 900 : 1000
  }));
  assert.throws(
    () => decodeFeeSharingConfig(buildSyntheticFeeConfig({ shareholders: elevenShares })),
    /exceeds maximum 10/
  );
});

test('17. FeeSharingConfig edge cases: sum != 10000, unrevoked admin, bad discriminator, truncated buffer', () => {
  const badSum = decodeFeeSharingConfig(
    buildSyntheticFeeConfig({
      active: 1,
      adminRevoked: 0,
      shareholders: [
        { fill: 0x03, bps: 6000 },
        { fill: 0x04, bps: 3500 }
      ]
    })
  );
  assert.equal(badSum.totalBps, 9500);
  assert.equal(badSum.validSum, false);
  assert.equal(badSum.adminRevoked, false);

  assert.throws(() => decodeFeeSharingConfig(new Uint8Array(79)), /at least 80 bytes/);
  assert.throws(
    () => decodeFeeSharingConfig(buildSyntheticFeeConfig({ discriminator: [0, 0, 0, 0, 0, 0, 0, 0] })),
    /Invalid FeeSharingConfig discriminator/
  );
  assert.throws(
    () => decodeFeeSharingConfig(buildSyntheticFeeConfig({ declaredCount: 3, truncateBytes: 0 })),
    /truncated/
  );
});

test('18. Fuzz/property test: 50 deterministic randomized binary layouts match safeMint and Lean theorems', () => {
  const nextRand = makePrng(0x20261203);

  for (let i = 0; i < 50; i++) {
    const mode = i % 5;

    if (mode === 4) {
      // Malformed random binary layouts: decoder must throw Error cleanly (never crash unexpectedly),
      // and scanToken2022Extensions must never throw on arbitrary bytes.
      const len = nextRand() % 240;
      const raw = new Uint8Array(len);
      for (let b = 0; b < len; b++) {
        raw[b] = nextRand() & 0xff;
      }
      if (len >= 82) {
        // Force invalid COption tag at offset 0 so decodeMintAccount deterministically rejects
        raw[0] = 2 + (nextRand() % 5);
        raw[1] = 0;
        raw[2] = 0;
        raw[3] = 0;
      }
      assert.throws(() => decodeMintAccount(raw), Error);
      const extScan = scanToken2022Extensions(raw);
      assert.equal(typeof extScan.safe, 'boolean');
      assert.equal(typeof extScan.malformed, 'boolean');
      continue;
    }

    // Valid randomized SPL Mint layouts across sizes 82..220
    const size = 82 + (nextRand() % 139);
    const mintOpt = nextRand() & 1;
    const freezeOpt = nextRand() & 1;
    const isInit = nextRand() & 1;
    const lo = BigInt(nextRand());
    const hi = BigInt(nextRand());
    const supply = (hi << 32n) | lo;
    const decimals = nextRand() % 19;

    const buf = buildSyntheticMint({
      size,
      mintAuthorityOption: mintOpt,
      mintAuthorityFill: nextRand() & 0xff,
      supply,
      decimals,
      isInitialized: isInit,
      freezeAuthorityOption: freezeOpt,
      freezeAuthorityFill: nextRand() & 0xff
    });

    const decoded = decodeMintAccount(buf);
    const expectedSafeMint = isInit === 1 && mintOpt === 0 && freezeOpt === 0;
    const actualSafeMint = decoded.initialized && decoded.mintRevoked && decoded.freezeRevoked;
    assert.equal(actualSafeMint, expectedSafeMint, `case ${i} safeMint mismatch`);
    assert.equal(decoded.supply, supply.toString());
    assert.equal(decoded.decimals, decimals);

    const leanSrc = generateLeanProof({
      mint: `FuzzMint${i}1111111111111111111111111111111`,
      programLabel: 'SPL Token',
      mintDecoded: decoded,
      slot: 1000 + i
    });
    assert.equal(/\bsorry\b/.test(leanSrc), false);
    assert.equal(/\baxiom\b/.test(leanSrc), false);
    if (expectedSafeMint) {
      assert.ok(leanSrc.includes('theorem observed_mint_safe'), `case ${i} expected observed_mint_safe`);
    } else {
      assert.ok(
        leanSrc.includes('theorem observed_mint_not_fully_revoked'),
        `case ${i} expected observed_mint_not_fully_revoked`
      );
    }
  }
});

test('19. inspectLiveMint integrates Token-2022 TLV scanning automatically (clean and dangerous) + FeeSharingConfig', async () => {
  const bonkAddr = 'DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263';
  const jupAddr = 'JUPyiwrYJFskUPiHa7hkeR8VUtAeFoSYbKedZNsDvCN';
  const feeAddr = '11111111111111111111111111111112';

  const cleanT22 = buildToken2022MintWithTlv({
    mintOptions: { mintAuthorityOption: 0, freezeAuthorityOption: 0, isInitialized: 1, supply: 1_000_000n },
    entries: [{ type: 18, payload: new Uint8Array(32) }]
  });
  const dangerousT22 = buildToken2022MintWithTlv({
    mintOptions: { mintAuthorityOption: 0, freezeAuthorityOption: 0, isInitialized: 1, supply: 1_000_000n },
    entries: [
      { type: 35, payload: new Uint8Array(32) }, // Permanent Delegate
      { type: 14, payload: new Uint8Array(64) } // Transfer Hook
    ]
  });
  const feeBytes = buildSyntheticFeeConfig({
    active: 1,
    adminRevoked: 1,
    shareholders: [{ fill: 0x55, bps: 10000 }]
  });

  const mockFetch = makeMockFetch(
    {
      [bonkAddr]: {
        data: [Buffer.from(cleanT22).toString('base64'), 'base64'],
        owner: TOKEN_2022_PROGRAM_ID,
        lamports: 1000000,
        executable: false
      },
      [jupAddr]: {
        data: [Buffer.from(dangerousT22).toString('base64'), 'base64'],
        owner: TOKEN_2022_PROGRAM_ID,
        lamports: 1000000,
        executable: false
      },
      [feeAddr]: {
        data: [Buffer.from(feeBytes).toString('base64'), 'base64'],
        owner: 'pfeeUxB6jkeY1Hxd7CsFCAjcbHA9rWtchMGdZ6VojVZ',
        lamports: 1000000,
        executable: false
      }
    },
    481234567
  );

  const cleanReport = await inspectLiveMint(bonkAddr, {
    fetchImpl: mockFetch,
    feeConfigAddress: feeAddr
  });
  assert.equal(cleanReport.ok, true);
  assert.equal(cleanReport.program, 'Token-2022');
  assert.equal(cleanReport.extensionsDecoded.safe, true);
  assert.equal(cleanReport.feeConfigDecoded.validSum, true);
  assert.equal(cleanReport.checks.length, 9);
  assert.ok(cleanReport.checks.every((c) => c.passed));
  assert.ok(cleanReport.leanSource.includes('theorem observed_strict_token2022_safe'));
  assert.ok(cleanReport.leanSource.includes('theorem observed_fee_admin_locked'));

  const dangerReport = await inspectLiveMint(jupAddr, { fetchImpl: mockFetch });
  assert.equal(dangerReport.ok, true);
  assert.equal(dangerReport.extensionsDecoded.safe, false);
  assert.equal(dangerReport.extensionsDecoded.dangerous.length, 2);
  const extCheck = dangerReport.checks.find((c) => c.id === 'token2022_extensions');
  assert.equal(extCheck.passed, false);
  assert.match(extCheck.detail, /Permanent Delegate/);
  assert.match(extCheck.detail, /Transfer Hook/);
  assert.ok(dangerReport.leanSource.includes('theorem observed_permanent_delegate_flagged'));
  assert.ok(dangerReport.leanSource.includes('theorem observed_transfer_hook_flagged'));
});

test('20. inspectLiveMint falls back explicitly to cached-snapshot for presets when RPC fails, and errors cleanly otherwise', async () => {
  const failingFetch = async () => {
    throw new Error('ECONNREFUSED');
  };

  const usdcAddr = 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v';
  const fallback = await inspectLiveMint(usdcAddr, { fetchImpl: failingFetch });
  assert.equal(fallback.ok, true);
  assert.equal(fallback.source, 'cached-snapshot');
  assert.equal(fallback.program, 'SPL Token');
  assert.equal(fallback.mintDecoded.mintRevoked, false);
  assert.equal(fallback.mintDecoded.freezeRevoked, false);
  assert.match(fallback.fallbackReason, /ECONNREFUSED/);

  const nonPreset = await inspectLiveMint(SPL_TOKEN_PROGRAM_ID, { fetchImpl: failingFetch });
  assert.equal(nonPreset.ok, false);
  assert.equal(nonPreset.source, 'error');

  const invalid = await inspectLiveMint('bad-address', { fetchImpl: failingFetch });
  assert.equal(invalid.ok, false);

  const notFound = await inspectLiveMint(SPL_TOKEN_PROGRAM_ID, {
    fetchImpl: makeMockFetch({})
  });
  assert.equal(notFound.ok, false);
  assert.match(notFound.error, /not found/i);
});

test('21. Real lean.exe --stdin kernel verification: SPL Mint and FeeSharingConfig proofs compile cleanly', () => {
  const bonkAddr = 'DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263';
  const bonkDecoded = decodeMintAccount(decodeBase64(PRESET_MINTS[bonkAddr].dataBase64));
  const safeFeeConfig = decodeFeeSharingConfig(
    buildSyntheticFeeConfig({
      active: 1,
      adminRevoked: 1,
      shareholders: [
        { fill: 0x0a, bps: 8000 },
        { fill: 0x0b, bps: 2000 }
      ]
    })
  );
  const activeCurve = decodeBondingCurve(buildSyntheticBondingCurve({ complete: 0 }));

  const safeLean = generateLeanProof({
    mint: bonkAddr,
    programLabel: 'SPL Token',
    mintDecoded: bonkDecoded,
    feeConfigDecoded: safeFeeConfig,
    bondingCurveDecoded: activeCurve,
    slot: 476762248
  });

  const usdcAddr = 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v';
  const usdcDecoded = decodeMintAccount(decodeBase64(PRESET_MINTS[usdcAddr].dataBase64));
  const mutableFeeConfig = decodeFeeSharingConfig(
    buildSyntheticFeeConfig({
      active: 1,
      adminRevoked: 0,
      shareholders: [{ fill: 0x0c, bps: 5000 }]
    })
  );

  const activeLean = generateLeanProof({
    mint: usdcAddr,
    programLabel: 'SPL Token',
    mintDecoded: usdcDecoded,
    feeConfigDecoded: mutableFeeConfig,
    slot: 476762248
  });

  assertLeanKernelCompiles('safe-spl-mint-fee-and-curve', safeLean);
  assertLeanKernelCompiles('active-spl-mint-and-mutable-fee', activeLean);
});

test('22. Real lean.exe --stdin kernel verification: Token-2022 extension proofs compile cleanly', () => {
  const cleanBuf = buildToken2022MintWithTlv({
    mintOptions: { mintAuthorityOption: 0, freezeAuthorityOption: 0, isInitialized: 1 },
    entries: [{ type: 18, payload: new Uint8Array(32) }]
  });
  const cleanLean = generateLeanProof({
    mint: 'Token2022Clean11111111111111111111111111111',
    programLabel: 'Token-2022',
    mintDecoded: decodeMintAccount(cleanBuf),
    extensionsDecoded: scanToken2022Extensions(cleanBuf),
    slot: 490000001
  });

  const dangerBuf = buildToken2022MintWithTlv({
    mintOptions: { mintAuthorityOption: 0, freezeAuthorityOption: 0, isInitialized: 1 },
    entries: [
      { type: 35, payload: new Uint8Array(32) },
      { type: 1, payload: new Uint8Array(108) },
      { type: 6, payload: new Uint8Array(1) },
      { type: 14, payload: new Uint8Array(64) }
    ]
  });
  const dangerLean = generateLeanProof({
    mint: 'Token2022Danger1111111111111111111111111111',
    programLabel: 'Token-2022',
    mintDecoded: decodeMintAccount(dangerBuf),
    extensionsDecoded: scanToken2022Extensions(dangerBuf),
    slot: 490000002
  });

  const malformedBuf = buildToken2022MintWithTlv({
    rawTlvTail: Uint8Array.from([14, 0, 99, 0, 1, 2])
  });
  const malformedLean = generateLeanProof({
    mint: 'Token2022BadTlv1111111111111111111111111111',
    programLabel: 'Token-2022',
    mintDecoded: decodeMintAccount(malformedBuf),
    extensionsDecoded: scanToken2022Extensions(malformedBuf),
    slot: 490000003
  });

  assertLeanKernelCompiles('token2022-clean-extensions', cleanLean);
  assertLeanKernelCompiles('token2022-all-dangerous-extensions', dangerLean);
  assertLeanKernelCompiles('token2022-malformed-tlv', malformedLean);
});

test('23. CLI --emit-lean writes valid Lean proof file against unreachable RPC fallback', () => {
  const dir = mkdtempSync(join(tmpdir(), 'mint-proof-cli-'));
  const outFile = join(dir, 'bonk.lean');
  try {
    const proc = spawnSync(
      process.execPath,
      ['bin/cli.mjs', 'BONK', '--rpc', 'http://127.0.0.1:1', '--emit-lean', outFile],
      {
        cwd: PKG_DIR,
        encoding: 'utf8'
      }
    );
    assert.equal(proc.status, 0, `CLI failed: ${proc.stderr}`);
    assert.match(proc.stdout, /Source:\s+cached-snapshot/);
    assert.match(proc.stdout, /\[PASS\] Mint authority revoked/);
    assert.equal(existsSync(outFile), true);
    const leanText = readFileSync(outFile, 'utf8');
    assert.match(leanText, /theorem observed_mint_safe/);
    assert.equal(/\bsorry\b/.test(leanText), false);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test('24. CLI --json prints valid machine-readable CI report', () => {
  const proc = spawnSync(
    process.execPath,
    ['bin/cli.mjs', 'USDC', '--rpc', 'http://127.0.0.1:1', '--json'],
    {
      cwd: PKG_DIR,
      encoding: 'utf8'
    }
  );
  assert.equal(proc.status, 0, `CLI --json failed: ${proc.stderr}`);
  const parsed = JSON.parse(proc.stdout);
  assert.equal(parsed.ok, true);
  assert.equal(parsed.mint, 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v');
  assert.equal(parsed.source, 'cached-snapshot');
  assert.equal(parsed.mintDecoded.mintRevoked, false);
  assert.equal(parsed.mintDecoded.freezeRevoked, false);
  assert.ok(Array.isArray(parsed.checks));
  assert.ok(parsed.leanSource.includes('theorem observed_mint_not_fully_revoked'));
});

test('25. CLI --verify executes real lean.exe kernel and reports exitCode=0 and elapsedMs', () => {
  const procText = spawnSync(
    process.execPath,
    ['bin/cli.mjs', 'BONK', '--rpc', 'http://127.0.0.1:1', '--verify'],
    {
      cwd: PKG_DIR,
      encoding: 'utf8',
      env: {
        ...process.env,
        PATH: `${ELAN_BIN}${delimiter}${process.env.PATH ?? ''}`
      }
    }
  );
  assert.equal(procText.status, 0, `CLI --verify failed: ${procText.stderr}`);
  assert.match(procText.stdout, /Lean 4 Kernel:\s+\[VERIFIED\] exit=0 elapsed=\d+(\.\d+)?ms/);

  const procJson = spawnSync(
    process.execPath,
    ['bin/cli.mjs', 'JUP', '--rpc', 'http://127.0.0.1:1', '--verify', '--json'],
    {
      cwd: PKG_DIR,
      encoding: 'utf8',
      env: {
        ...process.env,
        PATH: `${ELAN_BIN}${delimiter}${process.env.PATH ?? ''}`
      }
    }
  );
  assert.equal(procJson.status, 0, `CLI --verify --json failed: ${procJson.stderr}`);
  const parsed = JSON.parse(procJson.stdout);
  assert.equal(parsed.ok, true);
  assert.equal(parsed.verification.verified, true);
  assert.equal(parsed.verification.exitCode, 0);
  assert.equal(typeof parsed.verification.elapsedMs, 'number');
  assert.ok(parsed.verification.elapsedMs >= 0);
});
