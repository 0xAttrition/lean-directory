import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawn, spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  PACKAGE_META,
  RENT_EXEMPT_MIN_LAMPORTS,
  INVARIANTS,
  DEMO_BUGGY_DIFFS,
  demoBuggyDiffs,
  checkMoneyInvariants,
  checkSlippageGuard,
  verifyTxPolicy,
  scanSourceForMoneyBugs,
  inspectAiDiff,
  generatePreCommitHook,
  generateMcpConfig,
} from "../src/index.mjs";

const __filename = fileURLToPath(import.meta.url);
const __dirname = path.dirname(__filename);
const PKG_ROOT = path.resolve(__dirname, "..");
const BIN_PATH = path.join(PKG_ROOT, "bin", "agent-guard.mjs");

const VALID_INPUT = {
  poolLamports: 1_000_000,
  weights: [50, 30, 20],
  reserveLamports: 20_000_000,
  walletBalanceLamports: 100_000_000,
  feeBps: 250,
  quotedPrice: 1_000_000,
  poolPrice: 1_002_000,
  maxSlippageBps: 50,
  nowSec: 1_700_000_120,
  leaseUntilSec: 1_700_000_060,
};

const VALID_TX_POLICY = {
  amountLamports: 1_500_000,
  maxTxLamports: 50_000_000,
  rentFloorLamports: 890_880,
  programId: "11111111111111111111111111111111",
  allowedPrograms: [
    "11111111111111111111111111111111",
    "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA",
  ],
  dest: "7xKXtg2CW87d97TXJSDpbD5jBkheTqA83TZRuJosgAsU",
  withdrawTo: "7xKXtg2CW87d97TXJSDpbD5jBkheTqA83TZRuJosgAsU",
};

function envWithElan() {
  const env = { ...process.env };
  const elanBin = path.join(os.homedir(), ".elan", "bin");
  if (fs.existsSync(elanBin)) {
    const sep = process.platform === "win32" ? ";" : ":";
    const pathKey = Object.keys(env).find((k) => k.toLowerCase() === "path") ?? "PATH";
    env[pathKey] = `${elanBin}${sep}${env[pathKey] ?? ""}`;
  }
  return env;
}

function compileLeanSnippet(source, label) {
  const tmpFile = path.join(os.tmpdir(), `agent-guard-${label}-${Date.now()}-${Math.random().toString(36).slice(2)}.lean`);
  fs.writeFileSync(tmpFile, source, "utf8");
  try {
    return spawnSync("lake", ["env", "lean", tmpFile], {
      cwd: PKG_ROOT,
      env: envWithElan(),
      encoding: "utf8",
    });
  } finally {
    fs.rmSync(tmpFile, { force: true });
  }
}

// Deterministic xorshift64* PRNG for reproducible property tests
function createRng(seedBigInt) {
  let x = seedBigInt & ((1n << 64n) - 1n);
  return function nextBigInt(maxExclusive) {
    x ^= x >> 12n;
    x ^= (x << 25n) & ((1n << 64n) - 1n);
    x ^= x >> 27n;
    const out = (x * 2685821657736338717n) & ((1n << 64n) - 1n);
    return out % maxExclusive;
  };
}

// ============================================================================
// 1. Lean Library Parity & Proof Integrity
// ============================================================================

test("100% parity between INVARIANTS catalog and all 7 Lean modules (zero sorry/axiom)", () => {
  const leanModules = [
    { file: "MoneyMath.lean", module: "AgentGuard.MoneyMath", expectedCount: 12 },
    { file: "Slippage.lean", module: "AgentGuard.Slippage", expectedCount: 6 },
    { file: "Lease.lean", module: "AgentGuard.Lease", expectedCount: 5 },
    { file: "Transaction.lean", module: "AgentGuard.Transaction", expectedCount: 7 },
    { file: "Reconciliation.lean", module: "AgentGuard.Reconciliation", expectedCount: 5 },
    { file: "WireFormat.lean", module: "AgentGuard.WireFormat", expectedCount: 4 },
    { file: "Firewall.lean", module: "AgentGuard.Firewall", expectedCount: 7 },
  ];

  const diskLeanFiles = fs
    .readdirSync(path.join(PKG_ROOT, "AgentGuard"))
    .filter((f) => f.endsWith(".lean"))
    .sort();
  assert.deepEqual(
    diskLeanFiles,
    leanModules.map((m) => m.file).sort(),
    "All .lean modules in AgentGuard/ must be accounted for in parity test"
  );

  const foundQualified = [];
  for (const mod of leanModules) {
    const fullPath = path.join(PKG_ROOT, "AgentGuard", mod.file);
    const src = fs.readFileSync(fullPath, "utf8");
    const scan = scanSourceForMoneyBugs(src, fullPath);
    assert.equal(scan.ok, true, `${mod.file} must have 0 Lean scan violations`);
    assert.doesNotMatch(src, /\bsorry\b/, `${mod.file} must not contain sorry`);
    assert.doesNotMatch(src, /^\s*(?:private\s+|protected\s+)?axiom\b/m, `${mod.file} must not declare custom axiom`);

    const moduleTheorems = [...src.matchAll(/^theorem\s+([A-Za-z0-9_']+)/gm)].map((m) => m[1]);
    assert.equal(
      moduleTheorems.length,
      mod.expectedCount,
      `${mod.module} expected ${mod.expectedCount} theorems, found ${moduleTheorems.length}`
    );

    for (const name of moduleTheorems) {
      foundQualified.push(`${mod.module}.${name}`);
    }
  }

  assert.equal(foundQualified.length, 46);
  assert.equal(INVARIANTS.length, foundQualified.length);
  const catalogQualified = INVARIANTS.map((i) => i.theorem).sort();
  assert.deepEqual(catalogQualified, [...foundQualified].sort());

  for (const inv of INVARIANTS) {
    assert.equal(inv.theorem, `${inv.module}.${inv.shortName}`);
    assert.equal(inv.id, inv.shortName);
    assert.ok(inv.summary.length > 10);
    assert.ok(inv.statement.length > 5);
  }

  assert.equal(PACKAGE_META.sorryCount, 0);
  assert.equal(PACKAGE_META.customAxiomCount, 0);
});

test("AgentGuard.lean root file imports all 7 formal modules", () => {
  const rootSrc = fs.readFileSync(path.join(PKG_ROOT, "AgentGuard.lean"), "utf8");
  for (const mod of [
    "AgentGuard.MoneyMath",
    "AgentGuard.Slippage",
    "AgentGuard.Lease",
    "AgentGuard.Transaction",
    "AgentGuard.Reconciliation",
    "AgentGuard.WireFormat",
    "AgentGuard.Firewall",
  ]) {
    assert.match(rootSrc, new RegExp(`^import\\s+${mod.replace(".", "\\.")}$`, "m"));
  }
});

// ============================================================================
// 2. Money-Math Invariants & Randomized Property Tests
// ============================================================================

test("checkMoneyInvariants passes on valid parameters and produces a clean Lean snippet", () => {
  const res = checkMoneyInvariants(VALID_INPUT);
  assert.equal(res.ok, true);
  assert.equal(res.checks.length, 5);
  for (const check of res.checks) {
    assert.equal(check.passed, true, `Expected ${check.id} to pass: ${check.detail}`);
    assert.ok(check.theorem.startsWith("AgentGuard."));
  }
  assert.equal(res.metrics.payoutSum, "1000000");
  assert.equal(res.metrics.carryLamports, "0");
  assert.equal(res.metrics.feeLamports, "25000");
  assert.equal(res.metrics.netLamports, "975000");
  assert.equal(res.metrics.remainingBalance, "99000000");
  assert.match(res.leanSnippet, /import AgentGuard/);
  assert.match(res.leanSnippet, /lamport_split_conserved/);
  assert.match(res.leanSnippet, /bps_fee_bounded/);
  assert.match(res.leanSnippet, /reserve_floor_preserved/);
  assert.match(res.leanSnippet, /lease_lock_monotonic/);
  assert.doesNotMatch(res.leanSnippet, /\bsorry\b/);
});

test("checkMoneyInvariants conserves lamports with non-zero floor carry and huge BigInt values", () => {
  const res = checkMoneyInvariants({
    ...VALID_INPUT,
    poolLamports: "900719925474099311", // > Number.MAX_SAFE_INTEGER
    weights: [1, 1, 1],
    reserveLamports: "50000000",
    walletBalanceLamports: "900719925524099311",
  });
  assert.equal(res.ok, true);
  assert.equal(res.metrics.carryLamports, "2");
  assert.equal(
    BigInt(res.metrics.payoutSum) + BigInt(res.metrics.carryLamports),
    900719925474099311n
  );
});

test("property test: 50 randomized lamport pools (up to 10^18) and 1..40 recipients always conserve lamports", () => {
  const rng = createRng(0x5eeda9e71a9d0001n);
  const MAX_POOL = 1_000_000_000_000_000_000n; // 10^18 lamports

  for (let trial = 0; trial < 50; trial++) {
    const recipientCount = Number(rng(40n)) + 1; // 1..40 recipients
    const pool = trial === 0 ? 0n : trial === 1 ? MAX_POOL : rng(MAX_POOL + 1n);
    const weights = [];
    for (let i = 0; i < recipientCount; i++) {
      // Allow zero weights occasionally, ensure at least one positive weight
      const w = i === 0 ? rng(10_000n) + 1n : rng(10_000n);
      weights.push(w.toString());
    }
    const reserve = 20_000_000n;
    const balance = pool + reserve + rng(1_000_000n);

    const res = checkMoneyInvariants({
      ...VALID_INPUT,
      poolLamports: pool.toString(),
      weights,
      reserveLamports: reserve.toString(),
      walletBalanceLamports: balance.toString(),
      feeBps: Number(rng(10_001n)),
    });

    assert.equal(res.ok, true, `Trial ${trial} failed: ${JSON.stringify(res.checks)}`);
    const payouts = res.metrics.payouts.map(BigInt);
    const sumPayouts = payouts.reduce((acc, v) => acc + v, 0n);
    const carry = BigInt(res.metrics.carryLamports);

    assert.equal(payouts.length, recipientCount);
    assert.equal(sumPayouts, BigInt(res.metrics.payoutSum));
    assert.ok(sumPayouts <= pool, `Trial ${trial}: sum(payouts) ${sumPayouts} > pool ${pool}`);
    assert.ok(carry >= 0n, `Trial ${trial}: carry ${carry} < 0`);
    assert.equal(sumPayouts + carry, pool, `Trial ${trial}: conservation failed`);
    assert.equal(
      BigInt(res.metrics.feeLamports) + BigInt(res.metrics.netLamports),
      pool,
      `Trial ${trial}: fee + net !== pool`
    );
  }
});

test("checkMoneyInvariants rejects invalid weights and negative pool", () => {
  const emptyWeights = checkMoneyInvariants({ ...VALID_INPUT, weights: [] });
  assert.equal(emptyWeights.ok, false);
  assert.equal(emptyWeights.checks.find((c) => c.id === "lamport_split_conserved").passed, false);

  const zeroWeights = checkMoneyInvariants({ ...VALID_INPUT, weights: [0, 0] });
  assert.equal(zeroWeights.ok, false);
  assert.equal(zeroWeights.checks.find((c) => c.id === "lamport_split_conserved").passed, false);

  const floatWeight = checkMoneyInvariants({ ...VALID_INPUT, weights: [1.5, 2.5] });
  assert.equal(floatWeight.ok, false);
  assert.equal(floatWeight.checks.find((c) => c.id === "lamport_split_conserved").passed, false);

  const negPool = checkMoneyInvariants({ ...VALID_INPUT, poolLamports: -10 });
  assert.equal(negPool.ok, false);
  assert.equal(negPool.checks.find((c) => c.id === "lamport_split_conserved").passed, false);
});

test("checkMoneyInvariants enforces bps boundaries (0, 10000 pass; 10001 fails)", () => {
  const zeroBps = checkMoneyInvariants({ ...VALID_INPUT, feeBps: 0 });
  assert.equal(zeroBps.ok, true);
  assert.equal(zeroBps.metrics.feeLamports, "0");
  assert.equal(zeroBps.metrics.netLamports, String(VALID_INPUT.poolLamports));

  const fullBps = checkMoneyInvariants({ ...VALID_INPUT, feeBps: 10000 });
  assert.equal(fullBps.ok, true);
  assert.equal(fullBps.metrics.feeLamports, String(VALID_INPUT.poolLamports));
  assert.equal(fullBps.metrics.netLamports, "0");

  const overBps = checkMoneyInvariants({ ...VALID_INPUT, feeBps: 10001 });
  assert.equal(overBps.ok, false);
  const feeCheck = overBps.checks.find((c) => c.id === "bps_fee_bounded");
  assert.equal(feeCheck.passed, false);
  assert.match(feeCheck.detail, /10001/);
  assert.match(overBps.leanSnippet, /VIOLATION \(AgentGuard\.MoneyMath\.bps_fee_bounded\)/);
});

test("checkMoneyInvariants enforces reserve floor exact boundary and rejects breach", () => {
  const exact = checkMoneyInvariants({
    ...VALID_INPUT,
    poolLamports: 80_000_000,
    reserveLamports: 20_000_000,
    walletBalanceLamports: 100_000_000,
  });
  assert.equal(exact.ok, true);
  assert.equal(exact.metrics.remainingBalance, "20000000");

  const breach = checkMoneyInvariants({
    ...VALID_INPUT,
    poolLamports: 80_000_001,
    reserveLamports: 20_000_000,
    walletBalanceLamports: 100_000_000,
  });
  assert.equal(breach.ok, false);
  const reserveCheck = breach.checks.find((c) => c.id === "reserve_floor_preserved");
  assert.equal(reserveCheck.passed, false);
  assert.match(reserveCheck.detail, /breach gas reserve floor/);
});

test("checkMoneyInvariants & checkSlippageGuard reject excessive slippage and zero poolPrice", () => {
  const excess = checkMoneyInvariants({
    ...VALID_INPUT,
    quotedPrice: 1_050_000,
    poolPrice: 1_000_000,
    maxSlippageBps: 100,
  });
  assert.equal(excess.ok, false);
  assert.equal(excess.checks.find((c) => c.id === "slippage_guard_sound").passed, false);

  const zeroPool = checkSlippageGuard({
    quotedPrice: 1_000_000,
    poolPrice: 0,
    maxSlippageBps: 50,
  });
  assert.equal(zeroPool.passed, false);
  assert.match(zeroPool.detail, /poolPrice is 0/);

  const exactEqual = checkSlippageGuard({
    quotedPrice: 500_000,
    poolPrice: 500_000,
    maxSlippageBps: 0,
  });
  assert.equal(exactEqual.passed, true);

  const exactBoundary = checkSlippageGuard({
    quotedPrice: 995_000,
    poolPrice: 1_000_000,
    maxSlippageBps: 50,
  });
  assert.equal(exactBoundary.passed, true);
});

test("checkMoneyInvariants rejects active lease, zero duration, and replayed intent nonces", () => {
  const activeLease = checkMoneyInvariants({
    ...VALID_INPUT,
    nowSec: 1_700_000_050,
    leaseUntilSec: 1_700_000_060,
  });
  assert.equal(activeLease.ok, false);
  assert.equal(activeLease.checks.find((c) => c.id === "lease_lock_monotonic").passed, false);

  const zeroDur = checkMoneyInvariants({
    ...VALID_INPUT,
    leaseDurationSec: 0,
  });
  assert.equal(zeroDur.ok, false);
  assert.equal(zeroDur.checks.find((c) => c.id === "lease_lock_monotonic").passed, false);

  const replayedNonce = checkMoneyInvariants({
    ...VALID_INPUT,
    settledNonces: [101, 102, 103],
    intentNonce: 102,
  });
  assert.equal(replayedNonce.ok, false);
  assert.equal(replayedNonce.checks.find((c) => c.id === "intent_before_sign_unique").passed, false);

  const freshNonce = checkMoneyInvariants({
    ...VALID_INPUT,
    settledNonces: [101, 102, 103],
    intentNonce: 104,
  });
  assert.equal(freshNonce.ok, true);
  assert.equal(freshNonce.checks.find((c) => c.id === "intent_before_sign_unique").passed, true);
});

// ============================================================================
// 3. Transaction Policy Guardrails (verifyTxPolicy)
// ============================================================================

test("verifyTxPolicy passes on valid pre-sign transaction and generates clean Lean snippet", () => {
  assert.equal(RENT_EXEMPT_MIN_LAMPORTS, 890880n);
  const res = verifyTxPolicy(VALID_TX_POLICY);
  assert.equal(res.ok, true);
  assert.equal(res.checks.length, 4);
  for (const c of res.checks) {
    assert.equal(c.passed, true, `Expected ${c.id} to pass: ${c.detail}`);
    assert.ok(c.theorem.startsWith("AgentGuard.Transaction."));
  }
  assert.match(res.leanSnippet, /open AgentGuard\.Transaction/);
  assert.match(res.leanSnippet, /tx_policy_all_safe/);
  assert.doesNotMatch(res.leanSnippet, /\bsorry\b/);
});

test("verifyTxPolicy enforces rent-exempt floor boundary (890879 fails, 890880 passes)", () => {
  const belowAmount = verifyTxPolicy({
    ...VALID_TX_POLICY,
    amountLamports: 890879,
    rentFloorLamports: 890880,
  });
  assert.equal(belowAmount.ok, false);
  assert.equal(belowAmount.checks.find((c) => c.id === "payout_meets_rent_floor").passed, false);

  const belowConfigFloor = verifyTxPolicy({
    ...VALID_TX_POLICY,
    amountLamports: 890879,
    rentFloorLamports: 890879,
  });
  assert.equal(belowConfigFloor.ok, false);
  assert.equal(belowConfigFloor.checks.find((c) => c.id === "payout_meets_rent_floor").passed, false);

  const exactRent = verifyTxPolicy({
    ...VALID_TX_POLICY,
    amountLamports: 890880,
    rentFloorLamports: 890880,
  });
  assert.equal(exactRent.ok, true);
  assert.equal(exactRent.checks.find((c) => c.id === "payout_meets_rent_floor").passed, true);

  const higherCustomFloor = verifyTxPolicy({
    ...VALID_TX_POLICY,
    amountLamports: 1_500_000,
    rentFloorLamports: 2_000_000,
  });
  assert.equal(higherCustomFloor.ok, false);
  assert.equal(higherCustomFloor.checks.find((c) => c.id === "payout_meets_rent_floor").passed, false);
});

test("verifyTxPolicy enforces single-tx lamport cap boundary and huge BigInt values", () => {
  const atCap = verifyTxPolicy({
    ...VALID_TX_POLICY,
    amountLamports: "1000000000000000000",
    maxTxLamports: "1000000000000000000",
  });
  assert.equal(atCap.ok, true);
  assert.equal(atCap.checks.find((c) => c.id === "tx_cap_enforced").passed, true);

  const overCap = verifyTxPolicy({
    ...VALID_TX_POLICY,
    amountLamports: "1000000000000000001",
    maxTxLamports: "1000000000000000000",
  });
  assert.equal(overCap.ok, false);
  assert.equal(overCap.checks.find((c) => c.id === "tx_cap_enforced").passed, false);
});

test("verifyTxPolicy enforces program allowlist membership", () => {
  const unlisted = verifyTxPolicy({
    ...VALID_TX_POLICY,
    programId: "AttackerProgram11111111111111111111111111111",
  });
  assert.equal(unlisted.ok, false);
  assert.equal(unlisted.checks.find((c) => c.id === "allowlist_program_permitted").passed, false);

  const emptyList = verifyTxPolicy({
    ...VALID_TX_POLICY,
    allowedPrograms: [],
  });
  assert.equal(emptyList.ok, false);
  assert.equal(emptyList.checks.find((c) => c.id === "allowlist_program_permitted").passed, false);
});

test("verifyTxPolicy locks withdrawal destination to policy withdrawTo", () => {
  const wrongDest = verifyTxPolicy({
    ...VALID_TX_POLICY,
    dest: "DrainWallet111111111111111111111111111111111",
  });
  assert.equal(wrongDest.ok, false);
  assert.equal(wrongDest.checks.find((c) => c.id === "withdraw_destination_locked").passed, false);
  assert.match(wrongDest.leanSnippet, /VIOLATION \(AgentGuard\.Transaction\.withdraw_destination_locked\)/);

  const missingDest = verifyTxPolicy({
    ...VALID_TX_POLICY,
    dest: "",
  });
  assert.equal(missingDest.ok, false);
  assert.equal(missingDest.checks.find((c) => c.id === "withdraw_destination_locked").passed, false);
});

// ============================================================================
// 4. Static Money-Bug Scanner (scanSourceForMoneyBugs)
// ============================================================================

test("scanSourceForMoneyBugs produces 0 false positives on clean BigInt Solana code", () => {
  const cleanJs = [
    "// Math.round(poolLamports * 0.5) in a comment must be ignored",
    "/* Number(rawLamports) and sorry in block comment must be ignored */",
    'const helpText = "Never call Number(lamports) or Math.round(pool / 3)";',
    "export function distributeTreasury(walletBalanceLamports, reserveLamports, poolLamports, weights, feeBps) {",
    "  const bps = BigInt(feeBps);",
    "  if (bps < 0n || bps > 10000n) {",
    '    throw new RangeError("bps out of bounds");',
    "  }",
    "  if (walletBalanceLamports < reserveLamports + poolLamports) {",
    '    throw new Error("insufficient gas reserve");',
    "  }",
    "  const fee = (poolLamports * bps) / 10000n;",
    "  const distributable = poolLamports - fee;",
    "  const totalWeight = weights.reduce((acc, w) => acc + BigInt(w), 0n);",
    "  const payouts = weights.map((w) => (distributable * BigInt(w)) / totalWeight);",
    "  const paid = payouts.reduce((acc, v) => acc + v, 0n);",
    "  const carry = distributable - paid;",
    "  return { fee, payouts, carry, remaining: walletBalanceLamports - poolLamports };",
    "}",
  ].join("\n");

  const res = scanSourceForMoneyBugs(cleanJs, "treasury.mjs");
  assert.equal(res.ok, true, `Unexpected false positives: ${JSON.stringify(res.findings, null, 2)}`);
  assert.equal(res.findings.length, 0);
});

test("scanSourceForMoneyBugs catches floating-point lamport math with exact line numbers", () => {
  const buggyJs = [
    "export function badPayouts(poolLamports, weights) {",
    "  const total = weights.reduce((a, b) => a + b, 0);",
    "  const rounded = weights.map((w) => Math.round(poolLamports * (w / total)));",
    "  const floored = Math.floor(poolLamports * 0.05);",
    "  const fee = (poolLamports * 250) / 10000;",
    "  return { rounded, floored, fee };",
    "}",
  ].join("\n");

  const res = scanSourceForMoneyBugs(buggyJs, "payouts.js");
  assert.equal(res.ok, false);
  const floatFindings = res.findings.filter((f) => f.rule === "no-float-lamports");
  assert.deepEqual(
    floatFindings.map((f) => f.line),
    [3, 4, 5]
  );
  for (const f of floatFindings) {
    assert.equal(f.severity, "high");
    assert.equal(f.theorem, "AgentGuard.MoneyMath.lamport_split_conserved");
    assert.ok(f.snippet.length > 0);
    assert.ok(f.fix.length > 10);
  }
});

test("scanSourceForMoneyBugs catches unchecked bps even if string literal mentions <= 10000", () => {
  const buggyBps = [
    "export function computeFee(amountLamports, creatorFeeBps) {",
    '  const doc = "bps should satisfy <= 10000";',
    "  const fee = (amountLamports * BigInt(creatorFeeBps)) / 10000n;",
    "  return { doc, fee, net: amountLamports - fee };",
    "}",
  ].join("\n");

  const res = scanSourceForMoneyBugs(buggyBps, "fees.ts");
  assert.equal(res.ok, false);
  const bpsFindings = res.findings.filter((f) => f.rule === "require-bps-bound");
  assert.equal(bpsFindings.length, 1);
  assert.equal(bpsFindings[0].line, 3);
  assert.equal(bpsFindings[0].theorem, "AgentGuard.MoneyMath.bps_fee_bounded");

  const guardedBps = [
    "export function computeFee(amountLamports, creatorFeeBps) {",
    "  const bps = BigInt(creatorFeeBps);",
    "  if (bps < 0n || bps > 10000n) throw new RangeError('bad bps');",
    "  const fee = (amountLamports * bps) / 10000n;",
    "  return { fee, net: amountLamports - fee };",
    "}",
  ].join("\n");
  assert.equal(scanSourceForMoneyBugs(guardedBps, "fees.ts").ok, true);
});

test("scanSourceForMoneyBugs catches Number()/parseInt() casts on raw u64 lamports with exact lines", () => {
  const buggyCasts = [
    "export function decodeBalances(rpcResponse) {",
    "  const okCheck = Number.isInteger(42);",
    "  const raw = Number(rpcResponse.lamports);",
    "  const supply = parseInt(rpcResponse.tokenSupply, 10);",
    "  const safe = BigInt(rpcResponse.amount);",
    "  return { okCheck, raw, supply, safe };",
    "}",
  ].join("\n");

  const res = scanSourceForMoneyBugs(buggyCasts, "rpc.mjs");
  assert.equal(res.ok, false);
  const castFindings = res.findings.filter((f) => f.rule === "no-number-cast-u64");
  assert.deepEqual(
    castFindings.map((f) => f.line),
    [3, 4]
  );
});

test("scanSourceForMoneyBugs catches missing reserve floor check before withdraw/transfer", () => {
  const buggyWithdraw = [
    "export function withdrawAll(walletBalanceLamports) {",
    "  const amount = walletBalanceLamports;",
    "  return SystemProgram.transfer({ lamports: amount });",
    "}",
  ].join("\n");

  const res = scanSourceForMoneyBugs(buggyWithdraw, "sweep.ts");
  assert.equal(res.ok, false);
  const reserveFindings = res.findings.filter((f) => f.rule === "require-reserve-floor");
  assert.ok(reserveFindings.length >= 1);
  assert.equal(reserveFindings[0].line, 1);
  assert.equal(reserveFindings[0].theorem, "AgentGuard.MoneyMath.reserve_floor_preserved");

  const safeWithdraw = [
    "export function withdrawSafe(walletBalanceLamports, reserveLamports, amount) {",
    "  if (walletBalanceLamports < reserveLamports + amount) throw new Error('gas floor');",
    "  return SystemProgram.transfer({ lamports: amount });",
    "}",
  ].join("\n");
  assert.equal(scanSourceForMoneyBugs(safeWithdraw, "sweep.ts").ok, true);
});

test("Lean scans flag admit, native_decide and debug.skipKernelTC like sorry", () => {
  const lines = ["theorem a : 1 = 1 := by admit", "theorem b : 2 = 2 := by native_decide", "set_option debug.skipKernelTC true in", "theorem c : 3 = 3 := rfl"];
  const res = scanSourceForMoneyBugs(lines.join("\n"), "Holes.lean");
  assert.deepEqual(res.findings.filter((f) => f.rule === "no-sorry").map((f) => f.line), [1, 2, 3]);
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "leansvm-guard-holes-"));
  try {
    fs.writeFileSync(path.join(tmpDir, "Holes.lean"), lines.join("\n"), "utf8");
    const r = spawnSync(process.execPath, [BIN_PATH, "check", "--dir", tmpDir, "--no-lake", "--json"], { encoding: "utf8" });
    assert.equal(r.status, 1);
    assert.deepEqual(JSON.parse(r.stdout).violations.map((v) => v.line), [1, 2, 3]);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("scanSourceForMoneyBugs catches sorry/axiom in .lean files and ignores nested Lean comments", () => {
  const leanSrc = [
    "-- sorry in line comment is fine",
    "/- outer /- axiom fake : False -/ sorry still commented -/",
    "axiom bad_custom : 1 = 2",
    "theorem bad_proof : 1 = 2 := by",
    "  sorry",
  ].join("\n");

  const res = scanSourceForMoneyBugs(leanSrc, "Broken.lean");
  assert.equal(res.ok, false);
  assert.equal(res.findings.length, 2);
  assert.equal(res.findings[0].rule, "no-custom-axiom");
  assert.equal(res.findings[0].line, 3);
  assert.equal(res.findings[0].severity, "critical");
  assert.equal(res.findings[1].rule, "no-sorry");
  assert.equal(res.findings[1].line, 5);
  assert.equal(res.findings[1].severity, "critical");

  const cleanLean = [
    "-- sorry in comment",
    "/- axiom in block comment -/",
    "theorem ok_proof : 1 + 1 = 2 := by decide",
  ].join("\n");
  assert.equal(scanSourceForMoneyBugs(cleanLean, "Clean.lean").ok, true);
});

test("DEMO_BUGGY_DIFFS has 3 realistic PR bugs; inspectAiDiff flags every buggyCode and passes every fixedCode", () => {
  assert.equal(DEMO_BUGGY_DIFFS, demoBuggyDiffs);
  assert.equal(DEMO_BUGGY_DIFFS.length, 3);

  for (const diff of DEMO_BUGGY_DIFFS) {
    assert.ok(diff.id);
    assert.ok(diff.title);
    assert.ok(diff.summary);
    assert.ok(diff.buggyCode);
    assert.ok(diff.fixedCode);
    assert.ok(diff.leanViolation);
    assert.ok(diff.leanTheorem.startsWith("AgentGuard."));
    assert.ok(diff.leanProof.includes("theorem "));

    const inspected = inspectAiDiff({ diffId: diff.id });
    assert.equal(inspected.ok, true);
    assert.equal(inspected.findings.length, 1);

    const buggyScan = inspectAiDiff({ code: diff.buggyCode, filename: `${diff.id}.mjs` });
    assert.equal(buggyScan.ok, false, `Static scan should flag buggyCode for ${diff.id}`);

    const fixedScan = inspectAiDiff({ code: diff.fixedCode, filename: `${diff.id}.mjs` });
    assert.equal(
      fixedScan.ok,
      true,
      `Static scan should NOT flag fixedCode for ${diff.id}: ${JSON.stringify(fixedScan.findings)}`
    );
  }

  const sorryScan = inspectAiDiff({ code: "theorem broken : 1 = 2 := by sorry" });
  assert.equal(sorryScan.ok, false);
  assert.ok(sorryScan.findings.some((f) => f.id === "forbidden-sorry"));
});

// ============================================================================
// 5. Helpers & CLI (`init`, `check`, `scan`)
// ============================================================================

test("generatePreCommitHook and generateMcpConfig produce valid helpers", () => {
  const hook = generatePreCommitHook();
  assert.match(hook, /^#!\/usr\/bin\/env sh/);
  assert.match(hook, /leansvm-guard check/);

  const mcp = generateMcpConfig();
  assert.equal(mcp.mcpServers["leansvm-agent-guard"].command, "npx");
  assert.deepEqual(mcp.mcpServers["leansvm-agent-guard"].args, [
    "-y",
    "@leansvm/agent-guard",
    "mcp",
  ]);
});

test("CLI init writes .leansvm-guard.json and optional pre-commit hook", () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "leansvm-guard-init-"));
  try {
    const res = spawnSync(
      process.execPath,
      [BIN_PATH, "init", "--dir", tmpDir, "--write-hook", "--json"],
      { encoding: "utf8" }
    );
    assert.equal(res.status, 0, res.stderr);
    const out = JSON.parse(res.stdout);
    assert.equal(out.ok, true);
    assert.ok(fs.existsSync(path.join(tmpDir, ".leansvm-guard.json")));
    assert.ok(fs.existsSync(path.join(tmpDir, ".git", "hooks", "pre-commit")));
    const cfg = JSON.parse(fs.readFileSync(path.join(tmpDir, ".leansvm-guard.json"), "utf8"));
    assert.equal(cfg.forbidSorry, true);
    assert.equal(cfg.invariantsCount, 46);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("CLI check passes on package Lean files and blocks sorry/axiom in target files", () => {
  const cleanRes = spawnSync(
    process.execPath,
    [BIN_PATH, "check", "--dir", PKG_ROOT, "--no-lake", "--json"],
    { encoding: "utf8" }
  );
  assert.equal(cleanRes.status, 0, cleanRes.stderr);
  const cleanJson = JSON.parse(cleanRes.stdout);
  assert.equal(cleanJson.ok, true);
  assert.equal(cleanJson.violations.length, 0);
  assert.equal(cleanJson.scannedFiles.length, 8);

  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "leansvm-guard-check-"));
  try {
    fs.writeFileSync(
      path.join(tmpDir, "Bad.lean"),
      [
        "-- sorry in comment is ignored",
        "axiom bad_axiom : True",
        "theorem bad_thm : 1 = 2 := by sorry",
      ].join("\n"),
      "utf8"
    );
    const badRes = spawnSync(
      process.execPath,
      [BIN_PATH, "check", "--dir", tmpDir, "--no-lake", "--json"],
      { encoding: "utf8" }
    );
    assert.equal(badRes.status, 1);
    const badJson = JSON.parse(badRes.stdout);
    assert.equal(badJson.ok, false);
    assert.equal(badJson.violations.length, 2);
    assert.ok(badJson.violations.some((v) => v.rule === "no-sorry" && v.line === 3));
    assert.ok(badJson.violations.some((v) => v.rule === "no-custom-axiom" && v.line === 2));
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

test("CLI scan recursively scans JS/TS/Lean files with human and --json output and proper exit codes", () => {
  const tmpDir = fs.mkdtempSync(path.join(os.tmpdir(), "leansvm-guard-scan-"));
  try {
    const cleanSub = path.join(tmpDir, "clean");
    const buggySub = path.join(tmpDir, "buggy", "nested");
    fs.mkdirSync(cleanSub, { recursive: true });
    fs.mkdirSync(buggySub, { recursive: true });

    fs.writeFileSync(
      path.join(cleanSub, "safe.mjs"),
      [
        "export function split(poolLamports, weights) {",
        "  const total = weights.reduce((a, b) => a + b, 0n);",
        "  const payouts = weights.map((w) => (poolLamports * w) / total);",
        "  return { payouts, carry: poolLamports - payouts.reduce((a, b) => a + b, 0n) };",
        "}",
      ].join("\n"),
      "utf8"
    );
    fs.writeFileSync(
      path.join(cleanSub, "Proof.lean"),
      "theorem one_eq_one : 1 = 1 := rfl\n",
      "utf8"
    );

    const cleanHuman = spawnSync(process.execPath, [BIN_PATH, "scan", cleanSub], { encoding: "utf8" });
    assert.equal(cleanHuman.status, 0, cleanHuman.stderr);
    assert.match(cleanHuman.stdout, /PASS 0/);

    const cleanJsonRes = spawnSync(process.execPath, [BIN_PATH, "scan", cleanSub, "--json"], {
      encoding: "utf8",
    });
    assert.equal(cleanJsonRes.status, 0);
    const cleanJson = JSON.parse(cleanJsonRes.stdout);
    assert.equal(cleanJson.ok, true);
    assert.equal(cleanJson.scannedFiles.length, 2);
    assert.equal(cleanJson.findingCount, 0);

    fs.writeFileSync(
      path.join(buggySub, "bad.ts"),
      [
        "export function splitBad(poolLamports: number, w: number, total: number) {",
        "  const lamports = Number(poolLamports);",
        "  return Math.round(lamports * (w / total));",
        "}",
      ].join("\n"),
      "utf8"
    );
    fs.writeFileSync(
      path.join(buggySub, "Oops.lean"),
      "theorem oops : 2 = 3 := by sorry\n",
      "utf8"
    );

    const buggyHuman = spawnSync(process.execPath, [BIN_PATH, "scan", path.join(tmpDir, "buggy")], {
      encoding: "utf8",
    });
    assert.equal(buggyHuman.status, 1);
    assert.match(buggyHuman.stderr, /FAIL \[HIGH\]/);
    assert.match(buggyHuman.stderr, /FAIL \[CRITICAL\]/);

    const buggyJsonRes = spawnSync(
      process.execPath,
      [BIN_PATH, "scan", path.join(tmpDir, "buggy"), "--json"],
      { encoding: "utf8" }
    );
    assert.equal(buggyJsonRes.status, 1);
    const buggyJson = JSON.parse(buggyJsonRes.stdout);
    assert.equal(buggyJson.ok, false);
    assert.equal(buggyJson.scannedFiles.length, 2);
    assert.ok(buggyJson.findings.some((f) => f.rule === "no-number-cast-u64" && f.line === 2));
    assert.ok(buggyJson.findings.some((f) => f.rule === "no-float-lamports" && f.line === 3));
    assert.ok(buggyJson.findings.some((f) => f.rule === "no-sorry" && f.line === 1));

    const missingRes = spawnSync(
      process.execPath,
      [BIN_PATH, "scan", path.join(tmpDir, "does-not-exist"), "--json"],
      { encoding: "utf8" }
    );
    assert.equal(missingRes.status, 1);
    assert.equal(JSON.parse(missingRes.stdout).ok, false);
  } finally {
    fs.rmSync(tmpDir, { recursive: true, force: true });
  }
});

// ============================================================================
// 6. MCP Server (Newline JSON-RPC 2.0 + LSP Content-Length Framing)
// ============================================================================

test("MCP stdio server handles newline JSON-RPC 2.0 across all 7 tools and error paths", async () => {
  const child = spawn(process.execPath, [BIN_PATH, "mcp"], {
    stdio: ["pipe", "pipe", "pipe"],
  });

  const responses = [];
  let stdoutBuf = "";
  let stderrBuf = "";
  const waiters = [];

  child.stderr.on("data", (chunk) => {
    stderrBuf += chunk.toString("utf8");
  });

  child.stdout.on("data", (chunk) => {
    stdoutBuf += chunk.toString("utf8");
    let nl;
    while ((nl = stdoutBuf.indexOf("\n")) !== -1) {
      const line = stdoutBuf.slice(0, nl).trim();
      stdoutBuf = stdoutBuf.slice(nl + 1);
      if (!line) continue;
      const msg = JSON.parse(line);
      if (waiters.length > 0) {
        waiters.shift()(msg);
      } else {
        responses.push(msg);
      }
    }
  });

  function nextResponse() {
    if (responses.length > 0) return Promise.resolve(responses.shift());
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error(`MCP timeout. stderr: ${stderrBuf}`)), 5000);
      waiters.push((msg) => {
        clearTimeout(timer);
        resolve(msg);
      });
    });
  }

  async function rpc(id, method, params) {
    const req = id === null ? { jsonrpc: "2.0", method, params } : { jsonrpc: "2.0", id, method, params };
    child.stdin.write(JSON.stringify(req) + "\n");
    if (id === null) return null;
    return nextResponse();
  }

  try {
    const initRes = await rpc(1, "initialize", {
      protocolVersion: "2024-11-05",
      capabilities: {},
      clientInfo: { name: "test-newline", version: "1.0.0" },
    });
    assert.equal(initRes.jsonrpc, "2.0");
    assert.equal(initRes.id, 1);
    assert.equal(initRes.result.serverInfo.name, "@leansvm/agent-guard");

    await rpc(null, "notifications/initialized", {});

    const pingRes = await rpc(2, "ping", {});
    assert.equal(pingRes.id, 2);
    assert.deepEqual(pingRes.result, {});

    const listRes = await rpc(3, "tools/list", {});
    const toolNames = listRes.result.tools.map((t) => t.name).sort();
    assert.deepEqual(toolNames, [
      "check_slippage_guard",
      "check_transaction_firewall",
      "inspect_ai_diff",
      "list_invariants",
      "scan_code_for_money_bugs",
      "verify_money_math",
      "verify_tx_policy",
    ]);

    const invAll = await rpc(4, "tools/call", { name: "list_invariants", arguments: {} });
    assert.equal(JSON.parse(invAll.result.content[0].text).count, 46);

    const invTx = await rpc(5, "tools/call", {
      name: "list_invariants",
      arguments: { category: "transaction" },
    });
    assert.equal(JSON.parse(invTx.result.content[0].text).count, 7);

    const invRec = await rpc(6, "tools/call", {
      name: "list_invariants",
      arguments: { category: "reconciliation" },
    });
    assert.equal(JSON.parse(invRec.result.content[0].text).count, 5);

    const verifyPass = await rpc(7, "tools/call", {
      name: "verify_money_math",
      arguments: VALID_INPUT,
    });
    assert.equal(JSON.parse(verifyPass.result.content[0].text).ok, true);

    const verifyFail = await rpc(8, "tools/call", {
      name: "verify_money_math",
      arguments: { ...VALID_INPUT, feeBps: 15000 },
    });
    assert.equal(JSON.parse(verifyFail.result.content[0].text).ok, false);

    const slipRes = await rpc(9, "tools/call", {
      name: "check_slippage_guard",
      arguments: { quotedPrice: 10050, poolPrice: 10000, maxSlippageBps: 50 },
    });
    assert.equal(JSON.parse(slipRes.result.content[0].text).passed, true);

    const diffRes = await rpc(10, "tools/call", {
      name: "inspect_ai_diff",
      arguments: { diffId: "gas-reserve-drain" },
    });
    const diffPayload = JSON.parse(diffRes.result.content[0].text);
    assert.equal(diffPayload.ok, true);
    assert.equal(diffPayload.evaluation.ok, false);

    const scanRes = await rpc(11, "tools/call", {
      name: "scan_code_for_money_bugs",
      arguments: {
        filename: "bot.ts",
        code: "const lamports = Number(rawLamports);\nconst out = Math.floor(lamports * 0.1);",
      },
    });
    const scanPayload = JSON.parse(scanRes.result.content[0].text);
    assert.equal(scanPayload.ok, false);
    assert.equal(scanPayload.findings.length, 2);

    const txRes = await rpc(12, "tools/call", {
      name: "verify_tx_policy",
      arguments: VALID_TX_POLICY,
    });
    const txPayload = JSON.parse(txRes.result.content[0].text);
    assert.equal(txPayload.ok, true);
    assert.match(txPayload.leanSnippet, /tx_policy_all_safe/);

    const unknownTool = await rpc(13, "tools/call", { name: "nonexistent_tool", arguments: {} });
    assert.equal(unknownTool.result.isError, true);

    // Malformed JSON triggers JSON-RPC parse error (-32700)
    child.stdin.write("{not valid json\n");
    const parseErr = await nextResponse();
    assert.equal(parseErr.error.code, -32700);
  } finally {
    child.stdin.end();
    await new Promise((resolve) => child.once("exit", resolve));
  }
});

test("MCP stdio server handles LSP Content-Length framing (including multi-byte UTF-8 and chunked writes)", async () => {
  const child = spawn(process.execPath, [BIN_PATH, "mcp"], {
    stdio: ["pipe", "pipe", "pipe"],
  });

  let stdoutBuf = Buffer.alloc(0);
  let stderrBuf = "";
  const responses = [];
  const waiters = [];

  child.stderr.on("data", (chunk) => {
    stderrBuf += chunk.toString("utf8");
  });

  child.stdout.on("data", (chunk) => {
    stdoutBuf = Buffer.concat([stdoutBuf, chunk]);
    while (stdoutBuf.length > 0) {
      const headerEnd = stdoutBuf.indexOf("\r\n\r\n");
      if (headerEnd === -1) break;
      const headerText = stdoutBuf.subarray(0, headerEnd).toString("utf8");
      const match = /Content-Length:\s*(\d+)/i.exec(headerText);
      assert.ok(match, `Expected Content-Length header, got: ${headerText}`);
      const len = Number.parseInt(match[1], 10);
      const bodyStart = headerEnd + 4;
      if (stdoutBuf.length < bodyStart + len) break;
      const bodyBytes = stdoutBuf.subarray(bodyStart, bodyStart + len);
      assert.equal(bodyBytes.length, len);
      const msg = JSON.parse(bodyBytes.toString("utf8"));
      stdoutBuf = stdoutBuf.subarray(bodyStart + len);
      if (waiters.length > 0) {
        waiters.shift()(msg);
      } else {
        responses.push(msg);
      }
    }
  });

  function nextResponse() {
    if (responses.length > 0) return Promise.resolve(responses.shift());
    return new Promise((resolve, reject) => {
      const timer = setTimeout(() => reject(new Error(`LSP MCP timeout. stderr: ${stderrBuf}`)), 5000);
      waiters.push((msg) => {
        clearTimeout(timer);
        resolve(msg);
      });
    });
  }

  async function sendLsp(msg, { includeContentType = false, splitChunks = false } = {}) {
    const payload = JSON.stringify(msg);
    const byteLen = Buffer.byteLength(payload, "utf8");
    const header = includeContentType
      ? `Content-Type: application/vscode-jsonrpc; charset=utf-8\r\nContent-Length: ${byteLen}\r\n\r\n`
      : `Content-Length: ${byteLen}\r\n\r\n`;
    const frame = Buffer.from(header + payload, "utf8");
    if (splitChunks) {
      // Split across header and body to test incremental buffer assembly
      child.stdin.write(frame.subarray(0, 10));
      child.stdin.write(frame.subarray(10, header.length + 5));
      child.stdin.write(frame.subarray(header.length + 5));
    } else {
      child.stdin.write(frame);
    }
    return nextResponse();
  }

  try {
    const initRes = await sendLsp(
      {
        jsonrpc: "2.0",
        id: 101,
        method: "initialize",
        params: {
          protocolVersion: "2024-11-05",
          capabilities: {},
          clientInfo: { name: "lsp-client-✓", version: "1.0.0" },
        },
      },
      { includeContentType: true, splitChunks: true }
    );
    assert.equal(initRes.id, 101);
    assert.equal(initRes.result.serverInfo.name, "@leansvm/agent-guard");

    const scanRes = await sendLsp({
      jsonrpc: "2.0",
      id: 102,
      method: "tools/call",
      params: {
        name: "scan_code_for_money_bugs",
        arguments: {
          filename: "unicode.mjs",
          code: "// multi-byte comment: λ → ≤\nconst bad = Number(lamportsStr);",
        },
      },
    });
    assert.equal(scanRes.id, 102);
    const scanPayload = JSON.parse(scanRes.result.content[0].text);
    assert.equal(scanPayload.ok, false);
    assert.equal(scanPayload.findings[0].line, 2);

    const txRes = await sendLsp({
      jsonrpc: "2.0",
      id: 103,
      method: "tools/call",
      params: {
        name: "verify_tx_policy",
        arguments: { ...VALID_TX_POLICY, amountLamports: 890879 },
      },
    });
    assert.equal(txRes.id, 103);
    const txPayload = JSON.parse(txRes.result.content[0].text);
    assert.equal(txPayload.ok, false);
    assert.equal(txPayload.checks.find((c) => c.id === "payout_meets_rent_floor").passed, false);
  } finally {
    child.stdin.end();
    await new Promise((resolve) => child.once("exit", resolve));
  }
});

// ============================================================================
// 7. Real Lean 4 Kernel Compilation of Generated Proof Snippets
// ============================================================================

test("generated checkMoneyInvariants leanSnippet compiles cleanly with Lean 4 kernel", () => {
  const res = checkMoneyInvariants(VALID_INPUT);
  assert.equal(res.ok, true);
  const leanCheck = compileLeanSnippet(res.leanSnippet, "money-math");
  assert.equal(
    leanCheck.status,
    0,
    `Generated money-math leanSnippet failed Lean check:\n${leanCheck.stdout}\n${leanCheck.stderr}`
  );
});

test("generated verifyTxPolicy leanSnippet compiles cleanly with Lean 4 kernel", () => {
  const res = verifyTxPolicy(VALID_TX_POLICY);
  assert.equal(res.ok, true);
  const leanCheck = compileLeanSnippet(res.leanSnippet, "tx-policy");
  assert.equal(
    leanCheck.status,
    0,
    `Generated tx-policy leanSnippet failed Lean check:\n${leanCheck.stdout}\n${leanCheck.stderr}`
  );
});

test("concrete AgentGuard.Reconciliation proof obligations compile cleanly with Lean 4 kernel", () => {
  const snippet = [
    "import AgentGuard",
    "",
    "open AgentGuard.Reconciliation",
    "",
    "example : 400000 + derivedCarry 1000000 200000 400000 + 200000 = 1000000 :=",
    "  books_balance_exact 1000000 200000 400000 (by decide)",
    "",
    "example : walletAfterPayouts 5000000 1000000 400000 ≥ 5000000 + 200000 :=",
    "  (payer_own_sol_preserved 5000000 1000000 200000 400000 (by decide)).2",
    "",
    "example : derivedCarry 1000000 200000 (400000 + 150000) + 150000 = derivedCarry 1000000 200000 400000 :=",
    "  (incremental_payout_preserves_books 1000000 200000 400000 150000 (by decide)).1",
    "",
  ].join("\n");

  const leanCheck = compileLeanSnippet(snippet, "reconciliation");
  assert.equal(
    leanCheck.status,
    0,
    `Reconciliation proof snippet failed Lean check:\n${leanCheck.stdout}\n${leanCheck.stderr}`
  );
});
