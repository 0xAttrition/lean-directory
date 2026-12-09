// Wave-1 T1-D tests: Fix 1 (mint owner + fee-config binding), Fix 2 (tag 35 is unknown),
// TransferFeeConfig decoding and fee maths, scheduled fees, PDA derivation, RPC 429 handling,
// Lean static/axiom/mutation checks, and the v1 report contract.
// Live mainnet checks run only with MINT_PROOF_LIVE=1.
import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { readFileSync, readdirSync, mkdtempSync, writeFileSync, rmSync } from 'node:fs';
import { tmpdir } from 'node:os';
import { join } from 'node:path';
import {
  FEE_SHARING_DISCRIMINATOR,
  PRESET_MINTS,
  PUMP_FEE_PROGRAM_ID,
  SPL_TOKEN_PROGRAM_ID,
  TOKEN_2022_PROGRAM_ID,
  buildMintReport,
  calculateTransferFee,
  decodeBase58,
  decodeBase64,
  decodeDefaultAccountState,
  decodeFeeSharingConfig,
  decodeTransferFeeConfig,
  deriveSharingConfigAddress,
  encodeBase58,
  evaluateFeeConfig,
  findProgramAddress,
  getEpochFee,
  inspectLiveMint,
  isKnownExtensionType,
  isOnCurve,
  scanToken2022Extensions
} from '../src/index.mjs';
import {
  LAKE_BIN,
  LEAN_ENV,
  PKG_DIR,
  assertLeanKernelCompiles,
  buildSyntheticFeeConfig,
  buildSyntheticMint,
  buildToken2022MintWithTlv,
  buildTransferFeePayload,
  loadFixture,
  makePrng,
  makeRpcMock,
  rpcAccount
} from './helpers.mjs';

const MINT = 'DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263';
const SYSTEM_PROGRAM = '11111111111111111111111111111111';
const LEAN_FILES = readdirSync(join(PKG_DIR, 'MintProof')).map((f) => join(PKG_DIR, 'MintProof', f));
const LEAN_SOURCE = LEAN_FILES.map((f) => readFileSync(f, 'utf8')).join('\n');
const PUBLIC_THEOREMS = [...LEAN_SOURCE.matchAll(/^theorem\s+([A-Za-z0-9_']+)/gm)].map((m) => m[1]);
const revokedMint = () => buildSyntheticMint({ mintAuthorityOption: 0, freezeAuthorityOption: 0, isInitialized: 1 });

// ---------- Static (Lean) ----------

test('static: no sorry, custom axiom, native_decide or tag-35 extension constant in MintProof', () => {
  assert.doesNotMatch(LEAN_SOURCE, /\bsorry\b/);
  assert.doesNotMatch(LEAN_SOURCE, /^\s*axiom\s/m);
  assert.doesNotMatch(LEAN_SOURCE, /native_decide/);
  assert.doesNotMatch(LEAN_SOURCE, /:\s*UInt16\s*:=\s*35\b/);
  const js = readFileSync(join(PKG_DIR, 'src', 'index.mjs'), 'utf8');
  assert.doesNotMatch(js, /\b35:\s*['O]/, 'no tag-35 entry in JS extension tables');
});

test('static: lake build succeeds and #print axioms shows only propext, Classical.choice, Quot.sound', () => {
  const build = spawnSync(LAKE_BIN, ['build'], { cwd: PKG_DIR, encoding: 'utf8', env: LEAN_ENV });
  assert.equal(build.status, 0, `lake build failed:\n${build.stdout}\n${build.stderr}`);
  const dir = mkdtempSync(join(tmpdir(), 'mint-proof-axioms-'));
  try {
    const file = join(dir, 'Axioms.lean');
    writeFileSync(file, ['import MintProof', ...PUBLIC_THEOREMS.map((t) => `#print axioms MintProof.${t}`)].join('\n'));
    const proc = spawnSync(LAKE_BIN, ['env', 'lean', file], { cwd: PKG_DIR, encoding: 'utf8', env: LEAN_ENV });
    assert.equal(proc.status, 0, proc.stderr);
    const reports = proc.stdout.split(/\r?\n/).filter((l) => l.includes('axiom'));
    assert.equal(reports.length, PUBLIC_THEOREMS.length);
    for (const line of reports) {
      const used = line.includes('does not depend on any axioms')
        ? []
        : line.replace(/.*depends on axioms: \[/, '').replace(/\].*/, '').split(',').map((s) => s.trim());
      for (const ax of used) assert.ok(['propext', 'Classical.choice', 'Quot.sound'].includes(ax), line);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

// Mutation harness. Each file names its target theorem in the header and wraps the bug in
// BEGIN/END MUTATION markers. Stripping that block gives a matched positive control that must
// compile with the same `lake env lean` invocation; the mutant must then fail only inside the
// target theorem, never on imports, parsing or toolchain problems.
const INFRA_ERROR = /unknown module|unknown package|file not found|could not resolve|object file|unexpected token|unterminated|invalid 'import'/i;

function runLean(dir, name, source) {
  const file = join(dir, name);
  writeFileSync(file, source);
  const proc = spawnSync(LAKE_BIN, ['env', 'lean', file], { cwd: PKG_DIR, encoding: 'utf8', env: LEAN_ENV });
  const out = `${proc.stdout ?? ''}${proc.stderr ?? ''}`;
  const errorLines = [...out.matchAll(/:(\d+):\d+: error/g)].map((m) => Number(m[1]));
  return { proc, out, errorLines };
}

function checkMutation(dir, name, source) {
  const target = source.match(/REJECTS `([A-Za-z0-9_']+)`/)?.[1];
  assert.ok(target, `${name}: header must name the theorem the kernel rejects`);
  const lines = source.split('\n');
  const begin = lines.findIndex((l) => l.startsWith('-- BEGIN MUTATION'));
  const end = lines.findIndex((l) => l.startsWith('-- END MUTATION'));
  assert.ok(begin >= 0 && end > begin, `${name}: needs BEGIN/END MUTATION markers`);
  // Blank the block instead of deleting it so line numbers stay identical.
  const control = lines.map((l, i) => (i >= begin && i <= end ? '' : l)).join('\n');
  const thmStart = lines.findIndex((l) => l.startsWith(`theorem ${target} `)) + 1;
  const thmEnd = lines.findIndex((l, i) => i >= thmStart && /^(end |theorem |def )/.test(l));
  assert.ok(thmStart > 0 && thmEnd > thmStart, `${name}: theorem ${target} not found`);

  const ctl = runLean(dir, `Control_${name}`, control);
  assert.equal(ctl.proc.error, undefined, `${name} control: ${ctl.proc.error}`);
  assert.equal(ctl.proc.status, 0, `${name} control must compile:\n${ctl.out}`);
  assert.deepEqual(ctl.errorLines, [], `${name} control`);

  const mut = runLean(dir, `Mutant_${name}`, source);
  assert.equal(mut.proc.error, undefined, `${name} mutant: ${mut.proc.error}`);
  assert.notEqual(mut.proc.status, 0, `${name} must be rejected`);
  assert.doesNotMatch(mut.out, INFRA_ERROR, `${name}: infrastructure, import or parser failure`);
  assert.ok(mut.errorLines.length > 0, `${name}: no located error:\n${mut.out}`);
  for (const l of mut.errorLines) {
    assert.ok(l >= thmStart && l <= thmEnd, `${name}: error at line ${l} is outside ${target} (lines ${thmStart}-${thmEnd})\n${mut.out}`);
  }
}

test('mutation: each mutant fails inside its target theorem and its matched control compiles', () => {
  const files = readdirSync(join(PKG_DIR, 'mutations')).filter((f) => f.endsWith('.lean'));
  assert.ok(files.length >= 2);
  const dir = mkdtempSync(join(tmpdir(), 'mint-proof-mutations-'));
  try {
    for (const f of files) checkMutation(dir, f, readFileSync(join(PKG_DIR, 'mutations', f), 'utf8'));
    // Self-check: a broken import must fail the harness rather than count as a kill.
    const broken = readFileSync(join(PKG_DIR, 'mutations', files[0]), 'utf8').replace('import MintProof.TransferFee', 'import MintProof.Missing');
    assert.throws(() => checkMutation(dir, `broken_${files[0]}`, broken), assert.AssertionError);
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

// ---------- Fix 2: tag 35 and unknown tags ----------

test('Fix 2: TLV tag 35 is an unknown extension, never PermanentDelegate, never clean', () => {
  const buf = buildToken2022MintWithTlv({
    mintOptions: { isInitialized: 1 },
    entries: [{ type: 35, payload: new Uint8Array(32).fill(1) }]
  });
  const scan = scanToken2022Extensions(buf);
  assert.equal(scan.malformed, false);
  assert.deepEqual(scan.unknownTypes, [35]);
  assert.equal(scan.hasUnknownExtensions, true);
  assert.equal(scan.dangerous.length, 0);
  assert.equal(scan.extensions[0].name, 'UnknownExtension(35)');
  assert.equal(scan.safe, false);

  const report = buildMintReport({ address: MINT, programId: TOKEN_2022_PROGRAM_ID, data: buf });
  assert.equal(report.extensionScanStatus, 'unknown-extensions');
  assert.equal(report.extensions.permanentDelegate.present, false);
  assert.ok(report.flags.some((f) => f.id === 'unknown_token2022_extension' && /35/.test(f.detail)));
  assert.equal(report.flags.some((f) => /permanent/.test(f.id)), false);
});

test('Fix 2: tag 999 is unknown; tags 1..28 known (incl. 24-28), 0 and 29+ not', () => {
  for (let t = 1; t <= 28; t++) assert.equal(isKnownExtensionType(t), true, `tag ${t}`);
  for (const t of [0, 29, 35, 999, 65535]) assert.equal(isKnownExtensionType(t), false, `tag ${t}`);
  const scan = scanToken2022Extensions(
    buildToken2022MintWithTlv({ entries: [{ type: 999, payload: new Uint8Array(4) }, { type: 26, payload: new Uint8Array(33) }] })
  );
  assert.deepEqual(scan.unknownTypes, [999]);
  assert.equal(scan.extensions[1].name, 'Pausable');
});

test('Fix 2: certificate with an unknown tag compiles and states hasUnknownExtensions = true', () => {
  const buf = buildToken2022MintWithTlv({ entries: [{ type: 35, payload: new Uint8Array(32) }] });
  const report = buildMintReport({ address: MINT, programId: TOKEN_2022_PROGRAM_ID, data: buf, includeLean: true });
  assert.match(report.leanSource, /theorem observed_unknown_extensions/);
  assert.doesNotMatch(report.leanSource, /observed_strict_token2022_safe/);
  assertLeanKernelCompiles('unknown-tag-certificate', report.leanSource);
});

// ---------- TLV payload decoders ----------

test('decoders: TransferFeeConfig 108-byte layout, wrong size is malformed', () => {
  const payload = buildTransferFeePayload({
    configAuthorityFill: 0x11,
    withdrawAuthorityFill: 0,
    withheld: 42n,
    older: { epoch: 100n, maximumFee: 5000n, bps: 25 },
    newer: { epoch: 905n, maximumFee: (1n << 64n) - 1n, bps: 10000 }
  });
  const tf = decodeTransferFeeConfig(payload);
  assert.equal(tf.transferFeeConfigAuthority, encodeBase58(new Uint8Array(32).fill(0x11)));
  assert.equal(tf.withdrawWithheldAuthority, null);
  assert.equal(tf.withheldAmount, '42');
  assert.deepEqual(tf.olderTransferFee, { epoch: '100', maximumFee: '5000', transferFeeBps: 25 });
  assert.deepEqual(tf.newerTransferFee, { epoch: '905', maximumFee: '18446744073709551615', transferFeeBps: 10000 });
  assert.throws(() => decodeTransferFeeConfig(new Uint8Array(107)), /108 bytes/);

  const scan = scanToken2022Extensions(buildToken2022MintWithTlv({ entries: [{ type: 1, payload: new Uint8Array(100) }] }));
  assert.equal(scan.malformed, true);
  assert.match(scan.error, /TransferFeeConfig payload/);
});

test('decoders: MintCloseAuthority, DefaultAccountState, TransferHook, NonTransferable, Pausable', () => {
  const hook = new Uint8Array(64);
  hook.fill(0x21, 0, 32);
  hook.fill(0x42, 32, 64);
  const pausable = new Uint8Array(33).fill(0x33);
  pausable[32] = 1;
  const buf = buildToken2022MintWithTlv({
    entries: [
      { type: 3, payload: new Uint8Array(32).fill(0x0c) },
      { type: 6, payload: Uint8Array.of(2) },
      { type: 14, payload: hook },
      { type: 9, payload: new Uint8Array(0) },
      { type: 26, payload: pausable }
    ]
  });
  const r = buildMintReport({ address: MINT, programId: TOKEN_2022_PROGRAM_ID, data: buf });
  assert.equal(r.extensions.mintCloseAuthority.authority, encodeBase58(new Uint8Array(32).fill(0x0c)));
  assert.equal(r.extensions.defaultAccountState.state, 'frozen');
  assert.equal(r.extensions.transferHook.authority, encodeBase58(new Uint8Array(32).fill(0x21)));
  assert.equal(r.extensions.transferHook.programId, encodeBase58(new Uint8Array(32).fill(0x42)));
  assert.equal(r.extensions.nonTransferable.present, true);
  assert.equal(r.extensions.pausable.paused, true);
  const ids = r.flags.map((f) => f.id);
  for (const id of ['mint_close_authority_active', 'default_account_state_frozen', 'transfer_hook_active', 'non_transferable', 'mint_paused', 'pause_authority_active']) {
    assert.ok(ids.includes(id), id);
  }
  assert.equal(r.extensionScanStatus, 'flagged');
  assert.throws(() => decodeDefaultAccountState(Uint8Array.of(3)), /Invalid DefaultAccountState/);
});

test('decoders: revoked (all-zero) authorities decode to null and raise no active flags', () => {
  const buf = buildToken2022MintWithTlv({
    entries: [
      { type: 12, payload: new Uint8Array(32) },
      { type: 3, payload: new Uint8Array(32) },
      { type: 14, payload: new Uint8Array(64) }
    ]
  });
  const r = buildMintReport({ address: MINT, programId: TOKEN_2022_PROGRAM_ID, data: buf });
  assert.equal(r.extensions.permanentDelegate.present, true);
  assert.equal(r.extensions.permanentDelegate.active, false);
  assert.deepEqual(r.flags, []);
  assert.equal(r.extensionScanStatus, 'flagged', 'type-level classification mirrors isDangerousExtensionType');
});

test('decoders: a transfer-hook authority with no hook program yet is flagged (it can add one later)', () => {
  const hook = new Uint8Array(64);
  hook.fill(0x21, 0, 32);
  const buf = buildToken2022MintWithTlv({ entries: [{ type: 14, payload: hook }] });
  const r = buildMintReport({ address: MINT, programId: TOKEN_2022_PROGRAM_ID, data: buf });
  assert.equal(r.extensions.transferHook.programId, null);
  assert.deepEqual(r.flags.map((f) => f.id), ['transfer_hook_authority_active']);
});

// ---------- Transfer fee maths (mirror of MintProof.TransferFee) ----------

test('calculateTransferFee matches Token-2022 calculate_fee vectors (ceil, cap, zero cases)', () => {
  const fee = (bps, max) => ({ transferFeeBps: bps, maximumFee: String(max), epoch: '0' });
  assert.equal(calculateTransferFee(0n, fee(100, 1000)), 0n);
  assert.equal(calculateTransferFee(12345n, fee(0, 1000)), 0n);
  assert.equal(calculateTransferFee(1n, fee(1, 1000)), 1n, 'ceil: 1 * 1 / 10000 rounds up to 1');
  assert.equal(calculateTransferFee(10000n, fee(1, 1000)), 1n);
  assert.equal(calculateTransferFee(10001n, fee(1, 1000)), 2n);
  assert.equal(calculateTransferFee(1_000_000n, fee(250, 1000)), 1000n, 'capped by maximumFee');
  assert.equal(calculateTransferFee(1_000_000n, fee(250, 100_000)), 25_000n);
  assert.equal(calculateTransferFee((1n << 64n) - 1n, fee(10000, (1n << 64n) - 1n)), (1n << 64n) - 1n);
});

test('property: fee <= amount, fee <= maximumFee, received + fee = amount (2000 random cases)', () => {
  const rand = makePrng(0x7f3e);
  for (let i = 0; i < 2000; i++) {
    const amount = (BigInt(rand()) << 32n) | BigInt(rand());
    const f = { transferFeeBps: rand() % 10001, maximumFee: String((BigInt(rand()) << 16n) | BigInt(rand() & 0xffff)), epoch: '0' };
    const charged = calculateTransferFee(amount, f);
    assert.ok(charged <= amount);
    assert.ok(charged <= BigInt(f.maximumFee));
    const received = amount - charged;
    assert.equal(received + charged, amount);
    if (charged > 0n) assert.ok(received < amount);
  }
});

test('getEpochFee: newer applies exactly when epoch >= newer.epoch', () => {
  const cfg = {
    olderTransferFee: { epoch: '0', maximumFee: '0', transferFeeBps: 0 },
    newerTransferFee: { epoch: '905', maximumFee: '1000', transferFeeBps: 300 }
  };
  assert.equal(getEpochFee(cfg, 904), cfg.olderTransferFee);
  assert.equal(getEpochFee(cfg, 905), cfg.newerTransferFee);
  assert.equal(getEpochFee(cfg, 906n), cfg.newerTransferFee);
});

// ---------- Scheduled fee via inspectLiveMint ----------

function scheduledFeeMint() {
  return buildToken2022MintWithTlv({
    mintOptions: { isInitialized: 1 },
    entries: [
      {
        type: 1,
        payload: buildTransferFeePayload({
          configAuthorityFill: 0x44,
          older: { epoch: 0n, maximumFee: 0n, bps: 0 },
          newer: { epoch: 905n, maximumFee: 1_000_000n, bps: 500 }
        })
      }
    ]
  });
}

test('scheduled fee: zero fee now, 500 bps from epoch 905 is surfaced with both schedules', async () => {
  const rpc = makeRpcMock({ [MINT]: rpcAccount(scheduledFeeMint(), TOKEN_2022_PROGRAM_ID) }, { epoch: 903 });
  const r = await inspectLiveMint(MINT, { fetchImpl: rpc });
  assert.equal(r.ok, true);
  assert.deepEqual(rpc.calls.map((c) => c.method), ['getMultipleAccounts', 'getEpochInfo']);
  assert.equal(r.epoch, 903);
  const tf = r.extensions.transferFee;
  assert.equal(tf.activeFee.transferFeeBps, 0);
  assert.equal(tf.newerFee.transferFeeBps, 500);
  assert.equal(tf.newerFee.epoch, '905');
  assert.equal(tf.scheduledIncrease, true);
  const flag = r.flags.find((f) => f.id === 'scheduled_transfer_fee');
  assert.ok(flag);
  assert.equal(flag.theorem, 'MintProof.scheduled_fee_detected');
  assert.match(flag.detail, /epoch 905 \(current epoch 903\)/);
  assert.ok(r.flags.some((f) => f.id === 'transfer_fee_authority_active'));
  assert.match(r.leanSource, /theorem observed_scheduled_fee_increase/);
  assertLeanKernelCompiles('scheduled-fee-certificate', r.leanSource);
});

test('scheduled fee: at epoch >= newer.epoch the fee is active, not scheduled', async () => {
  const rpc = makeRpcMock({ [MINT]: rpcAccount(scheduledFeeMint(), TOKEN_2022_PROGRAM_ID) }, { epoch: 905 });
  const r = await inspectLiveMint(MINT, { fetchImpl: rpc });
  assert.equal(r.extensions.transferFee.activeFee.transferFeeBps, 500);
  assert.equal(r.extensions.transferFee.scheduledIncrease, false);
  const ids = r.flags.map((f) => f.id);
  assert.ok(ids.includes('transfer_fee_active'));
  assert.equal(ids.includes('scheduled_transfer_fee'), false);
  assertLeanKernelCompiles('active-fee-certificate', r.leanSource);
});

function feeMint(older, newer) {
  return buildToken2022MintWithTlv({
    mintOptions: { isInitialized: 1 },
    entries: [{ type: 1, payload: buildTransferFeePayload({ configAuthorityFill: 0, older, newer }) }]
  });
}

test('zero cap: 500 bps with maximumFee 0 is never scheduled or active (every transfer pays 0)', () => {
  const data = feeMint({ epoch: 0n, maximumFee: 0n, bps: 0 }, { epoch: 905n, maximumFee: 0n, bps: 500 });
  for (const epoch of [903, 905, null]) {
    const r = buildMintReport({ address: MINT, programId: TOKEN_2022_PROGRAM_ID, data, epoch, includeLean: epoch !== null });
    assert.equal(r.extensions.transferFee.scheduledIncrease, false, `epoch ${epoch}`);
    assert.equal(r.flags.some((f) => /transfer_fee|scheduled/.test(f.id)), false, `epoch ${epoch}`);
    if (epoch !== null) {
      assert.doesNotMatch(r.leanSource, /observed_scheduled_fee_increase/);
      assertLeanKernelCompiles(`zero-cap-${epoch}`, r.leanSource);
    }
  }
  assert.equal(calculateTransferFee((1n << 64n) - 1n, { transferFeeBps: 500, maximumFee: '0', epoch: '0' }), 0n);
});

test('zero cap: older 100 bps with cap 0 then newer 50 bps with cap 10 is an increase, cited to scheduled_fee_detected', () => {
  const data = feeMint({ epoch: 0n, maximumFee: 0n, bps: 100 }, { epoch: 905n, maximumFee: 10n, bps: 50 });
  const r = buildMintReport({ address: MINT, programId: TOKEN_2022_PROGRAM_ID, data, epoch: 903, includeLean: true });
  assert.equal(r.extensions.transferFee.scheduledIncrease, true);
  assert.equal(r.flags.find((f) => f.id === 'scheduled_transfer_fee').theorem, 'MintProof.scheduled_fee_detected');
  assert.equal(r.flags.some((f) => f.id === 'transfer_fee_active'), false);
  assert.match(r.leanSource, /theorem observed_scheduled_fee_increase/);
  assertLeanKernelCompiles('zero-cap-older-certificate', r.leanSource);
});

test('fee raise while a fee already charges cites transfer_fee_bounded, not scheduled_fee_detected', () => {
  const data = feeMint({ epoch: 0n, maximumFee: 1000n, bps: 100 }, { epoch: 905n, maximumFee: 1000n, bps: 300 });
  for (const epoch of [903, null]) {
    const r = buildMintReport({ address: MINT, programId: TOKEN_2022_PROGRAM_ID, data, epoch });
    assert.equal(r.flags.find((f) => f.id === 'scheduled_transfer_fee').theorem, 'MintProof.transfer_fee_bounded', `epoch ${epoch}`);
  }
});

test('SPL Token mint: no getEpochInfo call (epoch only fetched when a TransferFeeConfig exists)', async () => {
  const rpc = makeRpcMock({ [MINT]: rpcAccount(revokedMint(), SPL_TOKEN_PROGRAM_ID) });
  const r = await inspectLiveMint(MINT, { fetchImpl: rpc });
  assert.equal(r.ok, true);
  assert.equal(rpc.calls.length, 1);
  assert.equal(r.epoch, null);
});

// ---------- Fix 1: mint owner and fee-config binding ----------

test('Fix 1: System-owned mint address is rejected with INVALID_MINT_OWNER (422)', async () => {
  const rpc = makeRpcMock({ [MINT]: rpcAccount(revokedMint(), SYSTEM_PROGRAM) });
  const r = await inspectLiveMint(MINT, { fetchImpl: rpc });
  assert.equal(r.ok, false);
  assert.equal(r.errorCode, 'INVALID_MINT_OWNER');
  assert.equal(r.httpStatus, 422);
});

test('Fix 1: a 165-byte SPL token account is not decoded as a mint (MALFORMED_MINT 422)', async () => {
  const rpc = makeRpcMock({ [MINT]: rpcAccount(new Uint8Array(165), SPL_TOKEN_PROGRAM_ID) });
  const r = await inspectLiveMint(MINT, { fetchImpl: rpc });
  assert.equal(r.errorCode, 'MALFORMED_MINT');
  assert.equal(r.httpStatus, 422);
  const t22Account = buildToken2022MintWithTlv({ accountType: 2, entries: [{ type: 7, payload: new Uint8Array(0) }] });
  assert.throws(
    () => buildMintReport({ address: MINT, programId: TOKEN_2022_PROGRAM_ID, data: t22Account }),
    (e) => e.code === 'MALFORMED_MINT' && e.httpStatus === 422
  );
});

async function feeCase(feeAccount, opts = {}) {
  const canonical = await deriveSharingConfigAddress(MINT);
  const accounts = { [MINT]: rpcAccount(revokedMint(), SPL_TOKEN_PROGRAM_ID) };
  if (feeAccount) accounts[opts.at ?? canonical] = feeAccount;
  const rpc = makeRpcMock(accounts);
  const r = await inspectLiveMint(MINT, { fetchImpl: rpc, feeConfigAddress: opts.feeConfigAddress ?? null });
  return { r, rpc, canonical };
}

const goodConfig = () => buildSyntheticFeeConfig({ mintBytes: decodeBase58(MINT), shareholders: [{ fill: 9, bps: 10000 }] });

test('Fix 1: valid config at the canonical PDA is "valid" and decoded', async () => {
  const { r, canonical } = await feeCase(rpcAccount(goodConfig(), PUMP_FEE_PROGRAM_ID));
  assert.equal(r.feeConfigStatus, 'valid');
  assert.equal(r.pumpFeeSharing.checkedAddress, canonical);
  assert.equal(r.pumpFeeSharing.decoded.shareholders[0].bps, 10000);
});

test('Fix 1: System-owned fee config is invalid: wrong-owner', async () => {
  const { r } = await feeCase(rpcAccount(goodConfig(), SYSTEM_PROGRAM));
  assert.equal(r.feeConfigStatus, 'invalid');
  assert.equal(r.pumpFeeSharing.reason, 'wrong-owner');
  assert.equal(r.pumpFeeSharing.decoded, null);
  assert.ok(r.flags.some((f) => f.id === 'fee_config_invalid' && f.theorem === 'MintProof.fee_config_binding_sound'));
});

test('Fix 1: fee config decoded for a different mint is invalid: wrong-mint', async () => {
  const other = buildSyntheticFeeConfig({ mintFill: 0x77 });
  const { r } = await feeCase(rpcAccount(other, PUMP_FEE_PROGRAM_ID));
  assert.equal(r.feeConfigStatus, 'invalid');
  assert.equal(r.pumpFeeSharing.reason, 'wrong-mint');
});

test('Fix 1: a valid config substituted at a non-canonical address is invalid: non-canonical-address', async () => {
  const substitute = encodeBase58(new Uint8Array(32).fill(0x31));
  const { r, rpc } = await feeCase(rpcAccount(goodConfig(), PUMP_FEE_PROGRAM_ID), { at: substitute, feeConfigAddress: substitute });
  assert.equal(r.feeConfigStatus, 'invalid');
  assert.equal(r.pumpFeeSharing.reason, 'non-canonical-address');
  assert.equal(r.pumpFeeSharing.decoded, null);
  assert.deepEqual(rpc.calls[0].params[0], [MINT], 'substituted address is never fetched or trusted');
});

test('Fix 1: bad discriminator and malformed body are invalid with distinct reasons', async () => {
  const badDisc = goodConfig();
  badDisc[0] ^= 0xff;
  assert.equal((await feeCase(rpcAccount(badDisc, PUMP_FEE_PROGRAM_ID))).r.pumpFeeSharing.reason, 'bad-discriminator');
  const malformed = buildSyntheticFeeConfig({ mintBytes: decodeBase58(MINT), declaredCount: 11 });
  assert.equal((await feeCase(rpcAccount(malformed, PUMP_FEE_PROGRAM_ID))).r.pumpFeeSharing.reason, 'malformed');
});

test('Fix 1: missing account is "absent"; RPC failure with snapshot fallback is "fetch-failed"', async () => {
  const { r } = await feeCase(null);
  assert.equal(r.feeConfigStatus, 'absent');
  const usdc = 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v';
  const down = await inspectLiveMint(usdc, { fetchImpl: makeRpcMock({}, { status: 500 }) });
  assert.equal(down.ok, true);
  assert.equal(down.source, 'cached-snapshot');
  assert.equal(down.feeConfigStatus, 'fetch-failed');
  assert.equal(down.pumpFeeSharing.decoded, null);
});

test('Fix 1: evaluateFeeConfig accepts the real mainnet SharingConfig fixture at its derived PDA', async () => {
  const f = loadFixture('sharing-config-mainnet.json');
  assert.equal(await deriveSharingConfigAddress(f.mint), f.address);
  const account = { owner: f.owner, data: decodeBase64(f.dataBase64) };
  const ok = evaluateFeeConfig({ mintAddress: f.mint, canonicalAddress: f.address, checkedAddress: f.address, account });
  assert.equal(ok.status, 'valid');
  assert.equal(ok.decoded.bump, f.bump);
  assert.equal(ok.decoded.status, 'active');
  assert.equal(ok.decoded.totalBps, 10000);
  const wrong = evaluateFeeConfig({ mintAddress: MINT, canonicalAddress: f.address, checkedAddress: f.address, account });
  assert.equal(wrong.reason, 'wrong-mint');
  assert.deepEqual([...decodeBase64(f.dataBase64).subarray(0, 8)], [...FEE_SHARING_DISCRIMINATOR]);
  assert.throws(() => decodeFeeSharingConfig(Object.assign(decodeBase64(f.dataBase64), { 10: 2 })), /status byte/);
});

// ---------- PDA derivation ----------

test('pda.mjs matches 20 @solana/web3.js PDA vectors (bumps 249..255)', async () => {
  const vectors = loadFixture('pda-vectors.json');
  assert.equal(vectors.length, 20);
  for (const v of vectors) {
    const seeds = v.seedsHex.map((h) => Uint8Array.from(Buffer.from(h, 'hex')));
    const { address, bump } = await findProgramAddress(seeds, decodeBase58(v.programId));
    assert.equal(encodeBase58(address), v.address);
    assert.equal(bump, v.bump);
    assert.equal(isOnCurve(address), false);
  }
  // A real Ed25519 public key (the SPL Token program id is not a PDA but USDC's authority is a wallet) is on the curve.
  assert.equal(isOnCurve(decodeBase58('BJE5MMbqXjVwjAF7oxwPYXnTXDyspzZyt4vwenNw5ruG')), true);
});

// ---------- RPC: 429 and batching ----------

test('429: one upstream call, zero retries, RPC_RATE_LIMITED -> 503 with Retry-After 5', async () => {
  const rpc = makeRpcMock({}, { status: 429 });
  const r = await inspectLiveMint(MINT, { fetchImpl: rpc, fallback: 'none' });
  assert.equal(rpc.calls.length, 1);
  assert.equal(r.ok, false);
  assert.equal(r.errorCode, 'RPC_RATE_LIMITED');
  assert.equal(r.httpStatus, 503);
  assert.equal(r.retryAfter, 5);

  const jsonRpc429 = async () => ({ ok: true, status: 200, json: async () => ({ error: { code: 429, message: 'Too many requests' } }) });
  const r2 = await inspectLiveMint(MINT, { fetchImpl: jsonRpc429, fallback: 'none' });
  assert.equal(r2.errorCode, 'RPC_RATE_LIMITED');

  const presetRpc = makeRpcMock({}, { status: 429 });
  const preset = await inspectLiveMint('EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v', { fetchImpl: presetRpc });
  assert.equal(presetRpc.calls.length, 1, 'snapshot fallback adds no upstream calls');
  assert.equal(preset.source, 'cached-snapshot');
});

test('RPC errors never echo the RPC URL (may contain an API key)', async () => {
  const secretUrl = 'https://rpc.example/?api-key=SECRETVALUE';
  const throwing = async (url) => {
    throw new Error(`connect failed ${url}`);
  };
  const r = await inspectLiveMint(MINT, { rpcUrl: secretUrl, fetchImpl: throwing, fallback: 'none' });
  assert.equal(JSON.stringify(r).includes('SECRETVALUE'), false);
});

test('JSON-RPC error text is never copied: fixed text plus validated numeric code, strict and snapshot', async () => {
  const secretUrl = 'https://rpc.example/?api-key=SECRETVALUE';
  const usdc = 'EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v';
  const echo = (code) => async (url) => ({ ok: true, status: 200, json: async () => ({ error: { code, message: `bad request to ${url}` } }) });
  for (const code of [-32602, 'x SECRETVALUE', { toString: () => secretUrl }]) {
    const strict = await inspectLiveMint(MINT, { rpcUrl: secretUrl, fetchImpl: echo(code), fallback: 'none' });
    assert.equal(strict.ok, false);
    assert.equal(strict.errorCode, 'RPC_UNAVAILABLE');
    assert.equal(strict.error, `Solana RPC getMultipleAccounts returned error code ${typeof code === 'number' ? code : 'unknown'}`);
    const snap = await inspectLiveMint(usdc, { rpcUrl: secretUrl, fetchImpl: echo(code) });
    assert.equal(snap.source, 'cached-snapshot');
    for (const out of [strict, snap]) {
      const text = JSON.stringify(out);
      assert.equal(text.includes('SECRETVALUE'), false, text);
      assert.equal(text.includes('rpc.example'), false, text);
    }
  }
});

// ---------- Contract ----------

test('contract: v1 report shape, honest wording, no pass/fail verdict, flag theorems exist', async () => {
  const pyusd = loadFixture('pyusd-token2022-mainnet.json');
  const r = buildMintReport({
    address: pyusd.address,
    programId: pyusd.owner,
    data: decodeBase64(pyusd.dataBase64),
    slot: pyusd.slot,
    epoch: 900,
    feeConfig: { status: 'absent', decoded: null },
    includeLean: true
  });
  for (const k of ['ok', 'apiVersion', 'address', 'slot', 'epoch', 'program', 'programId', 'source', 'extensionScanStatus', 'feeConfigStatus', 'summary', 'mint', 'extensions', 'pumpFeeSharing', 'flags', 'proven', 'trusted', 'fetchedAt']) {
    assert.ok(k in r, k);
  }
  for (const k of ['permanentDelegate', 'transferFee', 'mintCloseAuthority', 'defaultAccountState', 'transferHook', 'unknownTypes', 'all']) {
    assert.ok(k in r.extensions, k);
  }
  assert.equal(r.apiVersion, 'v1');
  assert.ok(['clean', 'flagged', 'unknown-extensions', 'malformed'].includes(r.extensionScanStatus));
  assert.ok(['valid', 'absent', 'invalid', 'fetch-failed', 'unknown'].includes(r.feeConfigStatus));
  assert.equal(JSON.stringify(r).match(/"(verdict|passed)"/), null);
  assert.match(r.proven[0], /computed by the JS mirror/);
  assert.ok(r.trusted.some((t) => /RPC node honesty/.test(t)));
  assert.doesNotMatch(r.summary, /safe|verified|proven/i);
  assert.equal(r.extensions.permanentDelegate.active, true, 'PYUSD has a live permanent delegate');
  assert.equal(r.extensions.transferFee.present, true);
  for (const f of r.flags) {
    assert.ok(PUBLIC_THEOREMS.includes(f.theorem.replace('MintProof.', '')), `flag ${f.id} cites missing theorem ${f.theorem}`);
    assert.ok(['info', 'warning', 'high', 'critical'].includes(f.severity));
  }
  assertLeanKernelCompiles('pyusd-certificate', r.leanSource);
});

test('contract: active-authority SPL mint (USDC snapshot) gets info flags, never a failure verdict', async () => {
  const usdc = PRESET_MINTS.EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v;
  const r = buildMintReport({ address: usdc.mint, programId: usdc.programId, data: decodeBase64(usdc.dataBase64), slot: usdc.slot });
  assert.equal(r.ok, true);
  assert.deepEqual(r.flags.map((f) => [f.id, f.severity]), [['mint_authority_active', 'info'], ['freeze_authority_active', 'info']]);
  assert.equal(r.extensionScanStatus, 'clean');
  assert.equal('leanSource' in r, false, 'certificate only when includeLean is requested');
});

// ---------- Live (opt-in) ----------

const LIVE = process.env.MINT_PROOF_LIVE === '1';
test('live: 3 mainnet mints (SPL, Token-2022 with fees, pump.fun with SharingConfig)', { skip: !LIVE && 'set MINT_PROOF_LIVE=1' }, async () => {
  const rpcUrl = process.env.SOLANA_RPC_URL || undefined;
  const usdc = await inspectLiveMint('EPjFWdd5AufqSSqeM2qN1xzybapC8G4wEGGkZwyTDt1v', { rpcUrl, fallback: 'none' });
  assert.equal(usdc.ok, true, usdc.error);
  assert.equal(usdc.program, 'SPL Token');
  const pyusd = await inspectLiveMint('2b1kV6DkPAnxd5ixfnxCpjxmKwqjjaYmCZfHsFu24GXo', { rpcUrl, fallback: 'none' });
  assert.equal(pyusd.ok, true, pyusd.error);
  assert.equal(pyusd.extensions.transferFee.present, true);
  assert.ok(Number.isInteger(pyusd.epoch));
  const shared = loadFixture('sharing-config-mainnet.json');
  const pump = await inspectLiveMint(shared.mint, { rpcUrl, fallback: 'none' });
  assert.equal(pump.ok, true, pump.error);
  assert.equal(pump.feeConfigStatus, 'valid');
  assert.equal(pump.pumpFeeSharing.checkedAddress, shared.address);
});
