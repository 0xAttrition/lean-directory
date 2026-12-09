import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawn, spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  decodeSolanaTransaction,
  decodeAddressLookupTable,
  decodeTxString,
  classifyInstruction,
  encodeCompactU16,
  decodeCompactU16,
  parseMsgVersion,
  TxDecodeError,
  validateFirewallInput,
  evaluateTxFirewall,
  firewallViolations,
  FIREWALL_DEFAULT_POLICY,
} from "../src/index.mjs";
import {
  encodeBase58,
  decodeBase58,
  DEBIT_KINDS,
  AUTHORITY_KINDS,
  AUTHORITY_INIT_KINDS,
  UPGRADE_KINDS,
  CLOSE_KINDS,
} from "../src/tx-decoder.mjs";

const PKG_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const BIN_PATH = path.join(PKG_ROOT, "bin", "agent-guard.mjs");
const FIXTURES = path.join(PKG_ROOT, "test", "fixtures");
const MAINNET = JSON.parse(fs.readFileSync(path.join(FIXTURES, "mainnet-txs.json"), "utf8"));
const VECTORS = JSON.parse(fs.readFileSync(path.join(FIXTURES, "firewall-vectors.json"), "utf8"));

const SYS = "11111111111111111111111111111111";
const LOADER = "BPFLoaderUpgradeab1e11111111111111111111111";
const STAKE = "Stake11111111111111111111111111111111111111";
const TOKEN = "TokenkegQfeZyiNwAJbNbGKPFXCWuBvf9Ss623VQ5DA";
const T22 = "TokenzQdBNbLqP5VEhdkAS6EPFLC1PHnBqCXEpPxuEb";
const CB = "ComputeBudget111111111111111111111111111111";

function envWithElan() {
  const env = { ...process.env };
  const elanBin = path.join(os.homedir(), ".elan", "bin");
  const sep = process.platform === "win32" ? ";" : ":";
  const pathKey = Object.keys(env).find((k) => k.toLowerCase() === "path") ?? "PATH";
  env[pathKey] = `${elanBin}${sep}${env[pathKey] ?? ""}`;
  return env;
}

function runLean(source, label) {
  const tmp = path.join(os.tmpdir(), `agent-guard-fw-${label}-${process.pid}-${Date.now()}.lean`);
  fs.writeFileSync(tmp, source, "utf8");
  try {
    return spawnSync("lake", ["env", "lean", tmp], { cwd: PKG_ROOT, env: envWithElan(), encoding: "utf8" });
  } finally {
    fs.rmSync(tmp, { force: true });
  }
}

// ---------------------------------------------------------------------------
// Independent encoder written from the wire spec (https://solana.com/docs/core/transactions,
// https://docs.anza.xyz/proposals/versioned-transactions). Shares no code with the decoder.
// ---------------------------------------------------------------------------
function shortvec(n) {
  const out = [];
  for (;;) {
    let b = n & 0x7f;
    n >>= 7;
    if (n === 0) return [...out, b];
    out.push(b | 0x80);
  }
}
const key = (i) => encodeBase58(Uint8Array.from({ length: 32 }, (_, j) => (j === 0 ? 7 : (i * 31 + j) & 0xff)));
const u32 = (n) => [n & 0xff, (n >>> 8) & 0xff, (n >>> 16) & 0xff, (n >>> 24) & 0xff];
const u64 = (n) => {
  let v = BigInt(n);
  return Array.from({ length: 8 }, () => {
    const b = Number(v & 0xffn);
    v >>= 8n;
    return b;
  });
};

function buildTx({ version = "legacy", header = [1, 0, 0], keys, ixs, lookups = [], sigCount }) {
  const msg = [];
  if (version === "v0") msg.push(0x80);
  msg.push(...header, ...shortvec(keys.length));
  for (const k of keys) msg.push(...decodeBase58(k));
  msg.push(...new Uint8Array(32).fill(9)); // recent blockhash
  msg.push(...shortvec(ixs.length));
  for (const ix of ixs) {
    msg.push(ix.p, ...shortvec(ix.a.length), ...ix.a, ...shortvec(ix.d.length), ...ix.d);
  }
  if (version === "v0") {
    msg.push(...shortvec(lookups.length));
    for (const l of lookups) msg.push(...decodeBase58(l.key), ...shortvec(l.w.length), ...l.w, ...shortvec(l.r.length), ...l.r);
  }
  const n = sigCount ?? header[0];
  return Uint8Array.from([...shortvec(n), ...new Array(64 * n).fill(0), ...msg]);
}
const b64 = (bytes) => Buffer.from(bytes).toString("base64");

const ME = key(1);
const DEST = key(2);
const NONCE = key(3);
const OTHER = key(4);

// keys: [ME(signer, writable), DEST, NONCE, OTHER, SYS, LOADER, STAKE, TOKEN, T22, CB, SysvarRecentBlockhashes]
const KEYS = [ME, DEST, NONCE, OTHER, SYS, LOADER, STAKE, TOKEN, T22, CB, "SysvarRecentB1ockHashes11111111111111111111"];
const P = Object.fromEntries([SYS, LOADER, STAKE, TOKEN, T22, CB].map((k) => [k, KEYS.indexOf(k)]));
const HEADER = [1, 0, 7];
const ix = (prog, a, d) => ({ p: P[prog], a, d: Uint8Array.from(d) });
const tx = (ixs, extra = {}) => b64(buildTx({ header: HEADER, keys: KEYS, ixs, ...extra }));

const IX = {
  transfer: (lamports) => ix(SYS, [0, 1], [...u32(2), ...u64(lamports)]),
  createAccount: (lamports) => ix(SYS, [0, 1], [...u32(0), ...u64(lamports), ...u64(165), ...decodeBase58(TOKEN)]),
  createAccountWithSeed: (lamports, seed = "vault") => {
    const s = [...Buffer.from(seed)];
    return ix(SYS, [0, 1, 0], [...u32(3), ...decodeBase58(ME), ...u64(s.length), ...s, ...u64(lamports), ...u64(0), ...decodeBase58(SYS)]);
  },
  advanceNonce: () => ix(SYS, [2, 10, 0], u32(4)),
  withdrawNonce: (lamports) => ix(SYS, [2, 1, 10, 10, 0], [...u32(5), ...u64(lamports)]),
  tokenSetAuthority: () => ix(TOKEN, [3, 0], [6, 2, 1, ...decodeBase58(OTHER)]),
  upgrade: () => ix(LOADER, [3, 3, 2, 1, 10, 10, 3], u32(3)), // authority OTHER: no tracked debit
  stakeAuthorize: () => ix(STAKE, [3, 10, 0], [...u32(1), ...decodeBase58(OTHER), ...u32(1)]),
  stakeWithdraw: (lamports) => ix(STAKE, [3, 0, 10, 10, 0], [...u32(4), ...u64(lamports)]),
  tokenBurn: (amount) => ix(TOKEN, [3, 1, 0], [8, ...u64(amount)]),
  cuPrice: () => ix(CB, [], [3, ...u64(1000)]),
};

const RICH = { signerBalanceLamports: "100000000000" };

// ============================================================================
// 1. Lean-generated vectors: compact-u16 and version dispatch
// ============================================================================

test("compact-u16 and version dispatch match the Lean definitions on golden vectors", () => {
  const values = [0, 1, 127, 128, 129, 255, 256, 16383, 16384, 16385, 32767, 65534, 65535];
  const inputs = [
    [], [0], [0x7f], [0x80], [0x80, 0x00], [0x80, 0x01], [0xff, 0x7f], [0x80, 0x80], [0x80, 0x80, 0x00],
    [0x80, 0x80, 0x01], [0xff, 0xff, 0x03], [0xff, 0xff, 0x04], [0xff, 0xff, 0x80], [0x81, 0x80, 0x00],
    [0xc0, 0x01, 0x99], [0xff, 0xff, 0x01, 0x00],
  ];
  const bytes = Array.from({ length: 256 }, (_, i) => i);
  const src = [
    "import AgentGuard",
    "open AgentGuard.WireFormat",
    `#eval IO.println ((repr ((${JSON.stringify(values)} : List Nat).map encodeCompactU16)).pretty 100000)`,
    `#eval IO.println ((repr ((${JSON.stringify(inputs)} : List (List Nat)).map decodeCompactU16)).pretty 100000)`,
    `#eval IO.println ((repr ((List.range 256).map fun b => match parseMsgVersion b with | some .legacy => 0 | some .v0 => 1 | none => 2)).pretty 100000)`,
  ].join("\n");
  const res = runLean(src, "wire");
  assert.equal(res.status, 0, res.stdout + res.stderr);
  const [encLine, decLine, verLine] = res.stdout.trim().split(/\r?\n/);

  assert.equal(encLine.replace(/\s/g, ""), JSON.stringify(values.map(encodeCompactU16)));
  const jsDec = inputs.map((i) => {
    const r = decodeCompactU16(i);
    return r ? `some(${r[0]},${r[1]})` : "none";
  });
  assert.equal(decLine.replace(/\s/g, ""), `[${jsDec.join(",")}]`);
  const jsVer = bytes.map((b) => ({ legacy: 0, v0: 1 })[parseMsgVersion(b)] ?? 2);
  assert.equal(verLine.replace(/\s/g, ""), JSON.stringify(jsVer));

  // Exhaustive JS round-trip and canonicality over every u16 and every 1..3 byte prefix with a zero tail.
  for (let n = 0; n <= 65535; n++) {
    const enc = encodeCompactU16(n);
    assert.deepEqual(decodeCompactU16([...enc, 0xaa]), [n, enc.length]);
    assert.deepEqual(shortvec(n), enc, "spec encoder agrees");
  }
  for (let a = 0; a < 256; a++) {
    for (let b = 0; b < 256; b++) {
      for (const c of [0, 1, 3, 4, 0x7f, 0x80, 0xff]) {
        const r = decodeCompactU16([a, b, c]);
        if (r) assert.deepEqual([a, b, c].slice(0, r[1]), encodeCompactU16(r[0]));
      }
    }
  }
});

// ============================================================================
// 2. Lean-generated vectors: firewall policy lockstep
// ============================================================================

function vectorInputs(v) {
  const policyRaw = { ...VECTORS.basePolicy, ...(v.policy ?? {}) };
  const policy = { ...policyRaw, maxOutflow: BigInt(policyRaw.maxOutflow), minRentFloor: BigInt(policyRaw.minRentFloor) };
  const balance = v.balance === undefined ? "100000000000" : v.balance;
  const ctx = {
    signer: "ME",
    owned: v.owned ?? [],
    signerBalance: balance === null ? null : BigInt(balance),
    altResolved: v.alt ?? true,
    instructions: v.ixs.map(([programId, kind, source, lamports, controllers = [], unresolved = false]) => ({
      programId, kind, source, controllers, unresolved, lamports: lamports === null ? null : BigInt(lamports),
    })),
  };
  return { policy, ctx };
}

const POLICY_BOOLS = ["enforceAllowlist", "blockAuthorityChanges", "blockAuthorityInit", "blockProgramUpgrades", "blockCloseAccount", "blockTokenApprovals", "blockTokenBurns", "blockUnresolvedAlt"];

test("firewallViolations (JS) and AgentGuard.Firewall.violations (Lean) agree on every shared vector", () => {
  const leanLines = ["import AgentGuard", "open AgentGuard.Firewall"];
  const s = (x) => (x === null ? "none" : `some "${x}"`);
  for (const v of VECTORS.vectors) {
    const { policy, ctx } = vectorInputs(v);
    leanLines.push(
      `#eval IO.println ((repr (violations { maxOutflowLamports := ${policy.maxOutflow}, minRentFloorLamports := ${policy.minRentFloor}, allowedPrograms := [${policy.allowedPrograms.map((p) => `"${p}"`).join(", ")}], ${POLICY_BOOLS.map((k) => `${k} := ${policy[k]}`).join(", ")} } ` +
        `{ signer := "${ctx.signer}", owned := [${ctx.owned.map((o) => `"${o}"`).join(", ")}], signerBalance := ${ctx.signerBalance === null ? "none" : `some ${ctx.signerBalance}`}, altResolved := ${ctx.altResolved}, instructions := [${ctx.instructions
          .map((i) => `{ programId := "${i.programId}", kind := .${i.kind}, source := ${s(i.source)}, controllers := [${i.controllers.map((c) => `"${c}"`).join(", ")}], unresolved := ${i.unresolved}, lamports := ${i.lamports === null ? "none" : `some ${i.lamports}`} }`)
          .join(", ")}] })).pretty 100000)`
    );
  }
  const res = runLean(leanLines.join("\n"), "vectors");
  assert.equal(res.status, 0, res.stdout + res.stderr);
  const leanOut = res.stdout.trim().split(/\r?\n/).map((line) => [...line.matchAll(/Rule\.(\w+)/g)].map((m) => m[1]));
  assert.equal(leanOut.length, VECTORS.vectors.length);

  VECTORS.vectors.forEach((v, i) => {
    const { policy, ctx } = vectorInputs(v);
    const js = firewallViolations(policy, ctx).rules;
    assert.deepEqual(js, leanOut[i], `JS/Lean disagree on "${v.name}"`);
    assert.deepEqual(js, v.rules, `expected rules for "${v.name}"`);
  });
});

test("IxKind sets, debit/authority/close predicates and the default policy match Lean exactly", () => {
  const src = fs.readFileSync(path.join(PKG_ROOT, "AgentGuard", "Firewall.lean"), "utf8");
  const block = src.slice(src.indexOf("inductive IxKind"), src.indexOf("deriving Repr, DecidableEq"));
  const leanKinds = [...block.matchAll(/\|\s*(\w+)/g)].map((m) => m[1]);
  const all = `([${leanKinds.map((k) => `.${k}`).join(", ")}] : List IxKind)`;
  const res = runLean(
    [
      "import AgentGuard",
      "open AgentGuard.Firewall",
      ...["isDebit", "isAuthorityChange", "isAuthorityInit", "isProgramUpgrade", "isCloseOrSweep"].map((f) => `#eval IO.println ((repr (${all}.filter ${f})).pretty 100000)`),
      "#eval IO.println ((repr defaultPolicy).pretty 100000)",
    ].join("\n"),
    "kinds"
  );
  assert.equal(res.status, 0, res.stdout + res.stderr);
  const out = res.stdout.trim().split(/\r?\n/);
  const kinds = (line) => [...line.matchAll(/IxKind\.(\w+)/g)].map((m) => m[1]).sort();
  const sorted = (set) => [...set].sort();
  assert.deepEqual(sorted(DEBIT_KINDS), kinds(out[0]), "DEBIT_KINDS vs isDebit");
  assert.deepEqual(sorted(AUTHORITY_KINDS), kinds(out[1]), "AUTHORITY_KINDS vs isAuthorityChange");
  assert.deepEqual(sorted(AUTHORITY_INIT_KINDS), kinds(out[2]), "AUTHORITY_INIT_KINDS vs isAuthorityInit");
  assert.deepEqual(sorted(UPGRADE_KINDS), kinds(out[3]), "UPGRADE_KINDS vs isProgramUpgrade");
  assert.deepEqual(sorted(CLOSE_KINDS), kinds(out[4]), "CLOSE_KINDS vs isCloseOrSweep");

  const def = out.slice(5).join(" ");
  const field = (k) => def.match(new RegExp(`${k} := ([^,}]+)`))[1].trim();
  assert.equal(field("maxOutflowLamports"), FIREWALL_DEFAULT_POLICY.maxTotalOutflowLamports);
  assert.equal(field("minRentFloorLamports"), FIREWALL_DEFAULT_POLICY.minRentFloorLamports);
  for (const k of POLICY_BOOLS) assert.equal(field(k), String(FIREWALL_DEFAULT_POLICY[k]), `default ${k}`);
  assert.deepEqual([...def.matchAll(/"(\w+)"/g)].map((m) => m[1]), [...FIREWALL_DEFAULT_POLICY.allowedPrograms]);
  for (const k of POLICY_BOOLS) assert.equal(FIREWALL_DEFAULT_POLICY[k], true, `${k} defaults on`);

  // Every Lean kind is emitted by the JS classifier source and exercised by the shared vectors.
  const decoderSrc = ["tx-decoder.mjs", "firewall.mjs"].map((f) => fs.readFileSync(path.join(PKG_ROOT, "src", f), "utf8")).join("\n");
  const vectorKinds = new Set(VECTORS.vectors.flatMap((v) => v.ixs.map((i) => i[1])));
  for (const k of leanKinds) {
    assert.ok(decoderSrc.includes(`"${k}"`), `Lean kind ${k} missing from JS`);
    assert.ok(vectorKinds.has(k), `kind ${k} not exercised by shared vectors`);
  }
});

// ============================================================================
// 3. Differential: real mainnet transactions vs the Agave-decoded RPC message
// ============================================================================

test("decoder matches Agave's RPC decoding on real mainnet legacy and v0 transactions", () => {
  const decodable = MAINNET.transactions.filter((t) => t.oracle);
  assert.ok(decodable.some((t) => t.version === "legacy"));
  assert.ok(decodable.some((t) => t.version === 0 && t.oracle.message.addressTableLookups?.length > 0));

  for (const t of decodable) {
    const m = t.oracle.message;
    // Rebuild each lookup table sparsely from meta.loadedAddresses, in Agave's load order.
    const alts = {};
    let wi = 0;
    let ri = 0;
    for (const l of m.addressTableLookups ?? []) {
      const table = alts[l.accountKey] ?? Array(256).fill(SYS);
      for (const i of l.writableIndexes) table[i] = t.oracle.loadedAddresses.writable[wi++];
      for (const i of l.readonlyIndexes) table[i] = t.oracle.loadedAddresses.readonly[ri++];
      alts[l.accountKey] = table;
    }
    const d = decodeSolanaTransaction(decodeTxString(t.raw, "base64"), { addressLookupTables: alts });
    assert.equal(d.version, t.version === "legacy" ? "legacy" : "v0");
    assert.equal(d.signatures[0], t.signature);
    assert.deepEqual(d.staticAccountKeys, m.accountKeys);
    assert.equal(d.recentBlockhash, m.recentBlockhash);
    assert.deepEqual(d.header, m.header);
    assert.equal(d.instructions.length, m.instructions.length);
    d.instructions.forEach((ix, i) => {
      assert.equal(ix.programIdIndex, m.instructions[i].programIdIndex);
      assert.deepEqual(ix.accountIndexes, m.instructions[i].accounts);
      assert.equal(encodeBase58(ix.data), m.instructions[i].data);
    });
    assert.deepEqual(
      d.addressTableLookups.map((l) => ({ accountKey: l.accountKey, writableIndexes: l.writableIndexes, readonlyIndexes: l.readonlyIndexes })),
      m.addressTableLookups ?? []
    );
    if (t.version === 0) {
      assert.deepEqual(d.loadedAddresses, t.oracle.loadedAddresses);
      assert.equal(d.altResolved, true);
    }
    // Same bytes as base58 and hex decode identically.
    const bytes = decodeTxString(t.raw, "base64");
    assert.deepEqual(decodeSolanaTransaction(decodeTxString(encodeBase58(bytes), "base58"), { addressLookupTables: alts }).staticAccountKeys, m.accountKeys);
    assert.deepEqual(decodeSolanaTransaction(decodeTxString(Buffer.from(bytes).toString("hex"), "hex"), { addressLookupTables: alts }).recentBlockhash, m.recentBlockhash);
  }
});

test("real mainnet durable-nonce transaction: classified, isDurableNonceTx, and v1 transactions are rejected", () => {
  const legacy = MAINNET.transactions.find((t) => t.version === "legacy");
  // It calls two programs outside the default allowlist.
  const strict = evaluateTxFirewall({ transaction: legacy.raw, ...RICH, policy: { maxTotalOutflowLamports: "1000000000" } });
  assert.deepEqual(strict.violations.map((v) => v.rule), ["programNotAllowed"]);
  const res = evaluateTxFirewall({ transaction: legacy.raw, ...RICH, policy: { maxTotalOutflowLamports: "1000000000", enforceAllowlist: false } });
  assert.equal(res.isDurableNonceTx, true);
  assert.equal(res.instructions[0].kind, "advanceNonce");
  assert.ok(res.instructions.some((i) => i.kind === "transfer" && i.sourceAccount === res.signer));
  assert.equal(res.verdict, "no_top_level_violation");

  const v0 = MAINNET.transactions.find((t) => t.version === 0 && t.oracle.message.addressTableLookups?.length);
  const unresolved = evaluateTxFirewall({ transaction: v0.raw, ...RICH });
  assert.equal(unresolved.altResolved, false, JSON.stringify(unresolved.errors));
  assert.ok(unresolved.violations.some((v) => v.rule === "unresolvedAlt"));

  const v1 = MAINNET.transactions.find((t) => t.version === 1);
  const r1 = evaluateTxFirewall({ transaction: v1.raw });
  assert.equal(r1.verdict, "block");
  assert.match(r1.errors[0], /version 1/);
});

test("fuzz: 3000 mutated real and spec-built transactions only ever throw TxDecodeError", () => {
  let x = 0x9e3779b9;
  const rnd = (n) => {
    x ^= x << 13;
    x ^= x >>> 17;
    x ^= x << 5;
    return (x >>> 0) % n;
  };
  const seeds = [
    ...MAINNET.transactions.filter((t) => t.oracle).map((t) => decodeTxString(t.raw)),
    Buffer.from(tx([IX.advanceNonce(), IX.transfer(5), IX.tokenSetAuthority()]), "base64"),
  ];
  let decoded = 0;
  for (let i = 0; i < 3000; i++) {
    const bytes = Uint8Array.from(seeds[i % seeds.length]);
    const muts = 1 + rnd(4);
    for (let m = 0; m < muts; m++) bytes[rnd(bytes.length)] = rnd(256);
    const cut = rnd(10) === 0 ? bytes.subarray(0, rnd(bytes.length)) : bytes;
    try {
      const d = decodeSolanaTransaction(cut);
      d.instructions.forEach((ix) => classifyInstruction(ix));
      decoded++;
    } catch (err) {
      assert.ok(err instanceof TxDecodeError, `unexpected ${err?.constructor?.name}: ${err?.message}`);
    }
  }
  assert.ok(decoded > 0, "some mutations still decode");
});

// ============================================================================
// 4. Spec-built fixtures: policy behaviour end to end
// ============================================================================

test("System CreateAccount and CreateAccountWithSeed above the cap are blocked (REVIEW finding 3)", () => {
  const policy = { maxTotalOutflowLamports: "1000000000" };
  for (const build of [IX.createAccount, IX.createAccountWithSeed]) {
    const over = evaluateTxFirewall({ transaction: tx([build(1_000_000_001)]), ...RICH, policy });
    assert.equal(over.verdict, "block");
    assert.deepEqual(over.violations.map((v) => v.rule), ["outflowCap"]);
    assert.equal(over.signerLamportOutflow, "1000000001");
    const under = evaluateTxFirewall({ transaction: tx([build(1_000_000_000)]), ...RICH, policy });
    assert.equal(under.verdict, "no_top_level_violation", JSON.stringify(under.violations));
  }
});

test("WithdrawNonceAccount debits the nonce account; it counts if the nonce account or its authority is tracked", () => {
  const foreign = tx([ix(SYS, [2, 1, 10, 10, 3], [...u32(5), ...u64(5_000_000_000)])]); // authority OTHER
  const untracked = evaluateTxFirewall({ transaction: foreign, ...RICH });
  assert.equal(untracked.signerLamportOutflow, "0");
  assert.deepEqual(untracked.otherAccountOutflows, [{ index: 0, account: NONCE, lamports: "5000000000" }]);
  assert.equal(untracked.verdict, "no_top_level_violation");
  const tracked = evaluateTxFirewall({ transaction: foreign, ...RICH, trackedAccounts: [NONCE] });
  assert.deepEqual(tracked.violations.map((v) => v.rule), ["outflowCap"]);
  // Signer is the nonce authority: counted without tracking the nonce account.
  const own = evaluateTxFirewall({ transaction: tx([IX.withdrawNonce(5_000_000_000)]), ...RICH });
  assert.deepEqual(own.violations.map((v) => v.rule), ["outflowCap"]);
  assert.equal(own.trackedLamportOutflow, "5000000000");
});

test("AdvanceNonceAccount at index 0 sets isDurableNonceTx and blocks with SetAuthority or Upgrade", () => {
  const permissive = { blockAuthorityChanges: false, blockProgramUpgrades: false };
  const handover = IX.tokenSetAuthority(); // AccountOwner of NONCE, current owner ME
  for (const admin of [handover, IX.upgrade(), IX.stakeAuthorize()]) {
    const r = evaluateTxFirewall({ transaction: tx([IX.advanceNonce(), admin]), ...RICH, policy: permissive });
    assert.equal(r.isDurableNonceTx, true);
    assert.deepEqual(r.violations.map((v) => v.rule), admin === handover ? ["nonceWithAdmin", "tokenOutflow"] : ["nonceWithAdmin"]);
    assert.equal(r.violations[0].theorem, "AgentGuard.Firewall.durable_nonce_with_admin_blocked");
  }
  const later = evaluateTxFirewall({ transaction: tx([IX.cuPrice(), IX.advanceNonce(), IX.upgrade()]), ...RICH, policy: permissive });
  assert.equal(later.isDurableNonceTx, false);
  assert.deepEqual(later.violations.map((v) => v.rule), ["nonceWithAdmin"]);
});

// REVIEW-T1C finding 1: every lamport debit counts, and state-dependent ones block until bounded.
const WSOL = "So11111111111111111111111111111111111111112";
const IXD = {
  loaderDeploy: () => ix(LOADER, [0, 1, 3, 2, 10, 10, 4, 0], [...u32(2), ...u64(1000)]),
  loaderExtend: () => ix(LOADER, [1, 3, 4, 0], [...u32(6), ...u32(100)]),
  loaderClose: () => ix(LOADER, [3, 1, 0], u32(5)),
  reallocate: () => ix(T22, [3, 0, 4, 0], [29, 1, 0]),
  createNativeMint: () => ix(T22, [0, 1, 4], [31]),
  stakeMerge: () => ix(STAKE, [1, 3, 10, 10, 0], u32(7)),
  tokenTransfer: (amount) => ix(TOKEN, [3, 1, 0], [3, ...u64(amount)]),
  tokenTransferChecked: (amount, mintIndex) => ix(TOKEN, [3, mintIndex, 1, 0], [12, ...u64(amount), 9]),
  tokenClose: () => ix(TOKEN, [3, 1, 0], [9]),
  withdrawExcess: () => ix(T22, [3, 1, 0], [38]),
  unwrapAll: () => ix(TOKEN, [3, 1, 0], [45, 0]),
  unwrap: (amount) => ix(TOKEN, [3, 1, 0], [45, 1, ...u64(amount)]),
};
const rules = (r) => (r.violations ?? []).map((v) => v.rule);
const CLOSES_OK = { blockCloseAccount: false };

test("loader, Token-2022 and stake debits the review listed are counted or blocked as unquantified", () => {
  const cases = [
    ["loader DeployWithMaxDataLen payer rent", IXD.loaderDeploy(), { blockAuthorityInit: false }, ME],
    ["loader ExtendProgram payer rent", IXD.loaderExtend(), {}, ME],
    ["Token-2022 Reallocate payer rent", IXD.reallocate(), {}, ME],
    ["Token-2022 CreateNativeMint funder rent", IXD.createNativeMint(), {}, ME],
    ["stake Merge drains source via signer authority", IXD.stakeMerge(), CLOSES_OK, OTHER],
    ["loader Close by signer authority", IXD.loaderClose(), CLOSES_OK, OTHER],
    ["token CloseAccount by signer owner", IXD.tokenClose(), CLOSES_OK, OTHER],
    ["token WithdrawExcessLamports by signer owner", IXD.withdrawExcess(), CLOSES_OK, OTHER],
    ["token UnwrapLamports (all) by signer owner", IXD.unwrapAll(), CLOSES_OK, OTHER],
  ];
  for (const [name, instr, policy, source] of cases) {
    const r = evaluateTxFirewall({ transaction: tx([instr]), ...RICH, policy: { maxTotalOutflowLamports: "1000000000", ...policy } });
    assert.deepEqual(rules(r), ["unquantifiedDebit"], name);
    assert.equal(r.instructions[0].sourceAccount, source, name);
    assert.equal(r.instructions[0].lamportsOut, null, name);
    assert.deepEqual(r.needsDebitBounds.map((n) => [n.index, n.account]), [[0, source]], name);
    assert.match(r.needsDebitBounds[0].needs, new RegExp(source), name);
    // A caller bound over the cap blocks on the cap; one within the cap passes.
    const over = evaluateTxFirewall({ transaction: tx([instr]), ...RICH, debitBounds: { 0: "1000000001" }, policy: { maxTotalOutflowLamports: "1000000000", ...policy } });
    assert.deepEqual(rules(over), ["outflowCap"], `${name} bounded over cap`);
    const within = evaluateTxFirewall({ transaction: tx([instr]), ...RICH, debitBounds: { 0: "2039280" }, policy: { maxTotalOutflowLamports: "1000000000", ...policy } });
    assert.equal(within.verdict, "no_top_level_violation", `${name} bounded within cap: ${rules(within)}`);
  }
  // Closes and merges block by default, and their debit is still counted with closes permitted.
  for (const instr of [IXD.stakeMerge(), IXD.loaderClose(), IXD.tokenClose(), IXD.withdrawExcess(), IXD.unwrapAll()]) {
    assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([instr]), ...RICH })), ["unquantifiedDebit", "closeAccount"]);
    assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([instr]), ...RICH, debitBounds: { 0: "5" }, policy: CLOSES_OK })), ["outflowCap"]);
  }
  // UnwrapLamports with an amount is quantified from the bytes.
  const unwrap = evaluateTxFirewall({ transaction: tx([IXD.unwrap(7)]), ...RICH, policy: { ...CLOSES_OK, maxTotalOutflowLamports: "6" } });
  assert.deepEqual(rules(unwrap), ["outflowCap"]);
  assert.equal(unwrap.trackedLamportOutflow, "7");
});

test("SPL Token Transfer counts lamports; TransferChecked counts them only for a native mint, and token units per mint", () => {
  const policy = { maxTotalOutflowLamports: "1000000000" };
  const plain = evaluateTxFirewall({ transaction: tx([IXD.tokenTransfer(2_000_000_000)]), ...RICH, policy });
  assert.deepEqual(rules(plain), ["outflowCap", "tokenOutflow"]);
  assert.equal(plain.trackedLamportOutflow, "2000000000");
  const keys = [...KEYS, WSOL];
  const txk = (ixs) => b64(buildTx({ header: [1, 0, 8], keys, ixs }));
  const native = evaluateTxFirewall({ transaction: txk([IXD.tokenTransferChecked(2_000_000_000, 11)]), ...RICH, policy });
  assert.deepEqual(rules(native), ["outflowCap"]);
  const nonNative = evaluateTxFirewall({ transaction: txk([IXD.tokenTransferChecked(2_000_000_000, 2)]), ...RICH, policy });
  assert.deepEqual(rules(nonNative), ["tokenOutflow"]); // audit 5a: mint NONCE has no tokenOutflowCaps entry
  assert.equal(nonNative.trackedLamportOutflow, "0");
  const capped = { ...policy, tokenOutflowCaps: { [NONCE]: "2000000000" } };
  assert.equal(evaluateTxFirewall({ transaction: txk([IXD.tokenTransferChecked(2_000_000_000, 2)]), ...RICH, policy: capped }).verdict, "no_top_level_violation");
});

// REVIEW-T1C finding 2: authority operations, standalone and behind a durable nonce.
const AUTH = {
  assign: () => ix(SYS, [0], [...u32(1), ...decodeBase58(OTHER)]),
  allocateWithSeed: () => ix(SYS, [1, 0], [...u32(9), ...decodeBase58(ME), ...u64(4), 1, 2, 3, 4, ...u64(10), ...decodeBase58(OTHER)]),
  assignWithSeed: () => ix(SYS, [1, 0], [...u32(10), ...decodeBase58(ME), ...u64(4), 1, 2, 3, 4, ...decodeBase58(OTHER)]),
  stakeSetLockup: () => ix(STAKE, [3, 0], [...u32(6), 1, ...u64(99), 0, 1, ...decodeBase58(OTHER)]),
  stakeSetLockupChecked: () => ix(STAKE, [3, 0, 1], [...u32(12), 0, 1, ...u64(5)]),
  tokenInitAccount: () => ix(TOKEN, [1, 3], [18, ...decodeBase58(ME)]), // DEST not created in this tx
  mintCloseAuthority: () => ix(T22, [3], [25, 1, ...decodeBase58(OTHER)]),
  permanentDelegate: () => ix(T22, [3], [35, ...decodeBase58(OTHER)]),
  initializeNonce: () => ix(SYS, [2, 10, 10], [...u32(6), ...decodeBase58(ME)]),
  tokenInitMint: () => ix(TOKEN, [3, 10], [0, 6, ...decodeBase58(ME), 0]),
};
const ALL_OFF = { blockAuthorityChanges: false, blockAuthorityInit: false, blockProgramUpgrades: false };

test("authority changes and initialisations block standalone and always block behind a durable nonce", () => {
  const expected = {
    assign: ["assign", "authorityChange"],
    allocateWithSeed: ["allocateWithSeed", "authorityChange"],
    assignWithSeed: ["assignWithSeed", "authorityChange"],
    stakeSetLockup: ["stakeSetLockup", "authorityChange"],
    stakeSetLockupChecked: ["stakeSetLockup", "authorityChange"],
    tokenInitAccount: ["tokenInitAccount", "authorityInit"],
    mintCloseAuthority: ["tokenAuthorityInit", "authorityInit"],
    permanentDelegate: ["tokenAuthorityInit", "authorityInit"],
    initializeNonce: ["initializeNonce", "authorityInit"],
    tokenInitMint: ["tokenInitMint", "authorityInit"],
  };
  for (const [name, build] of Object.entries(AUTH)) {
    const [kind, rule] = expected[name];
    const alone = evaluateTxFirewall({ transaction: tx([build()]), ...RICH });
    assert.equal(alone.instructions[0].kind, kind, name);
    const reshape = name === "assign" ? ["signerAccountReshape"] : []; // targets the signer's wallet
    assert.deepEqual(rules(alone), [rule, ...reshape], name);
    assert.equal(alone.violations[0].theorem, "AgentGuard.Firewall.authority_operations_blocked");
    assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([build()]), ...RICH, policy: ALL_OFF })), reshape, name);
    const nonce = evaluateTxFirewall({ transaction: tx([IX.advanceNonce(), build()]), ...RICH, policy: ALL_OFF });
    assert.deepEqual(rules(nonce), ["nonceWithAdmin", ...reshape], `${name} behind a durable nonce`);
  }
});

// REVIEW-T1C-r2: removals and signer-created token accounts pass by default.
test("Revoke and InitializeAccount on a token account the signer just created pass by default", () => {
  const revoke = ix(TOKEN, [3, 0], [5]);
  assert.equal(evaluateTxFirewall({ transaction: tx([revoke]), ...RICH }).verdict, "no_top_level_violation");
  assert.equal(evaluateTxFirewall({ transaction: tx([IX.advanceNonce(), revoke]), ...RICH }).verdict, "no_top_level_violation");

  const policy = { maxTotalOutflowLamports: "2039280" };
  const init3 = ix(TOKEN, [1, 3], [18, ...decodeBase58(ME)]);
  const created = evaluateTxFirewall({ transaction: tx([IX.createAccount(2039280), init3]), ...RICH, policy });
  assert.deepEqual(created.instructions.map((i) => i.kind), ["createAccount", "tokenInitCreatedAccount"]);
  assert.equal(created.verdict, "no_top_level_violation", JSON.stringify(rules(created)));
  // Init before the create, a create owned by another program, or a create the signer did not fund: still authorityInit.
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([init3, IX.createAccount(2039280)]), ...RICH, policy })), ["authorityInit"]);
  const sysOwned = ix(SYS, [0, 1], [...u32(0), ...u64(2039280), ...u64(165), ...decodeBase58(SYS)]);
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([sysOwned, init3]), ...RICH, policy })), ["authorityInit"]);
  const otherFunds = ix(SYS, [3, 1], [...u32(0), ...u64(2039280), ...u64(165), ...decodeBase58(TOKEN)]);
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([otherFunds, init3]), ...RICH, policy })), ["authorityInit"]);
  // The signer must fund the full rent-exempt minimum for the account's size (165 bytes: 2039280).
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([IX.createAccount(2039279), init3]), ...RICH, policy })), ["authorityInit"]);
  // CreateAccountWithSeed qualifies on the same terms.
  const seeded = ix(SYS, [0, 1, 0], [...u32(3), ...decodeBase58(ME), ...u64(4), 1, 2, 3, 4, ...u64(2039280), ...u64(165), ...decodeBase58(TOKEN)]);
  const s = evaluateTxFirewall({ transaction: tx([seeded, init3]), ...RICH, policy });
  assert.equal(s.instructions[1].kind, "tokenInitCreatedAccount");
  assert.equal(s.verdict, "no_top_level_violation", JSON.stringify(rules(s)));
});

// REVIEW-T1C-r4: stake Split hands the source's authorities to a destination that may hold lamports.
test("stake Split is an authority change, and a tracked destination's prior balance needs a bound", () => {
  const split = ix(STAKE, [3, 1, 3], [...u32(3), ...u64(5)]); // source OTHER, destination DEST, authority OTHER
  const OFF = { blockAuthorityChanges: false };
  const alone = evaluateTxFirewall({ transaction: tx([split]), ...RICH });
  assert.equal(alone.instructions[0].kind, "stakeSplit");
  assert.deepEqual(rules(alone), ["authorityChange"]);
  assert.equal(alone.violations[0].theorem, "AgentGuard.Firewall.authority_operations_blocked");
  assert.equal(evaluateTxFirewall({ transaction: tx([split]), ...RICH, policy: OFF }).verdict, "no_top_level_violation");

  const dest = evaluateTxFirewall({ transaction: tx([split]), ...RICH, trackedAccounts: [DEST], policy: OFF });
  assert.deepEqual(rules(dest), ["unquantifiedDebit"]);
  assert.match(dest.needsDebitBounds[0].needs, new RegExp(`prior balance of destination ${DEST}`));
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([split]), ...RICH, trackedAccounts: [DEST], debitBounds: { 0: "6" }, policy: OFF })), ["outflowCap"]);
  assert.equal(evaluateTxFirewall({ transaction: tx([split]), ...RICH, trackedAccounts: [DEST], debitBounds: { 0: "6" }, policy: { ...OFF, maxTotalOutflowLamports: "6" } }).verdict, "no_top_level_violation");
  // The source debit still counts from a tracked source.
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([split]), ...RICH, trackedAccounts: [OTHER], policy: OFF })), ["outflowCap"]);

  // Behind a durable nonce it always blocks.
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([IX.advanceNonce(), split]), ...RICH, policy: OFF })), ["nonceWithAdmin"]);
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([IX.advanceNonce(), split]), ...RICH, trackedAccounts: [DEST], policy: OFF })), ["nonceWithAdmin", "unquantifiedDebit"]);
});

// REVIEW-T1C-r3: CreateAccountAllowPrefund reassigns the owner of an account that may hold lamports.
test("CreateAccountAllowPrefund is an ownership change, never exempts InitializeAccount, and counts the prior balance", () => {
  const prefund = (accts, lamports) => ix(SYS, accts, [...u32(13), ...u64(lamports), ...u64(165), ...decodeBase58(TOKEN)]);
  const init3On = (i) => ix(TOKEN, [i, 3], [18, ...decodeBase58(OTHER)]);
  const ALL_OFF_EXCEPT_INIT = { blockAuthorityChanges: false, blockAuthorityInit: false };
  const cases = [
    ["bare prefund of an untracked account", [prefund([1], 0)], ["authorityChange"]],
    ["prefund + InitializeAccount3", [prefund([1], 0), init3On(1)], ["authorityChange", "authorityInit"]],
    ["prefund funded by the signer + InitializeAccount3", [prefund([1, 0], 2039280), init3On(1)], ["unquantifiedDebit", "authorityChange", "authorityInit"]],
    ["prefunded signer wallet handed to an outside owner", [prefund([0], 0), init3On(0)], ["unquantifiedDebit", "authorityChange", "authorityInit"]],
  ];
  for (const [name, ixs, expected] of cases) {
    const alone = evaluateTxFirewall({ transaction: tx(ixs), ...RICH });
    assert.deepEqual(rules(alone), expected, name);
    assert.equal(alone.instructions[0].kind, "createAccountAllowPrefund", name);
    if (ixs.length > 1) assert.equal(alone.instructions[1].kind, "tokenInitAccount", `${name}: no exemption`);
    const nonce = evaluateTxFirewall({ transaction: tx([IX.advanceNonce(), ...ixs]), ...RICH, policy: ALL_OFF_EXCEPT_INIT });
    assert.equal(rules(nonce)[0], "nonceWithAdmin", `${name} behind a durable nonce`);
  }
  // The signer's own wallet: even with ownership changes allowed, its balance must be bounded.
  const wallet = evaluateTxFirewall({ transaction: tx([prefund([0], 0)]), ...RICH, policy: { blockAuthorityChanges: false } });
  assert.deepEqual(rules(wallet), ["unquantifiedDebit"]);
  assert.match(wallet.needsDebitBounds[0].needs, new RegExp(`prior balance of ${ME}`));
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([prefund([0], 0)]), ...RICH, debitBounds: { 0: "1" }, policy: { blockAuthorityChanges: false } })), ["outflowCap"]);
});

// REVIEW-T1C-r2 finding 1: loader upgrade and deploy drain buffers and ProgramData.
test("loader Upgrade and Deploy debits count for every drained account, independent of upgrade permission", () => {
  // Upgrade accounts: 0 ProgramData, 1 program, 2 buffer, 3 spill, 4 rent, 5 clock, 6 authority.
  const upgrade = ix(LOADER, [3, 3, 2, 1, 10, 10, 3], u32(3)); // buffer NONCE, ProgramData OTHER, authority OTHER
  for (const tracked of [[NONCE], [OTHER]]) {
    const r = evaluateTxFirewall({ transaction: tx([upgrade]), ...RICH, trackedAccounts: tracked, policy: { blockProgramUpgrades: false } });
    assert.deepEqual(rules(r), ["unquantifiedDebit"], `tracked ${tracked}`);
    assert.match(r.needsDebitBounds[0].needs, new RegExp(`buffer ${NONCE}.*ProgramData ${OTHER}`));
    const over = evaluateTxFirewall({ transaction: tx([upgrade]), ...RICH, trackedAccounts: tracked, debitBounds: { 0: "1" }, policy: { blockProgramUpgrades: false } });
    assert.deepEqual(rules(over), ["outflowCap"]);
  }
  const signerAuthority = ix(LOADER, [3, 3, 2, 1, 10, 10, 0], u32(3));
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([signerAuthority]), ...RICH })), ["unquantifiedDebit", "programUpgrade"]);
  assert.equal(evaluateTxFirewall({ transaction: tx([upgrade]), ...RICH, policy: { blockProgramUpgrades: false } }).verdict, "no_top_level_violation");

  // Deploy with a separate payer (DEST) and authority (OTHER), tracking only the buffer (NONCE).
  const deploy = ix(LOADER, [1, 3, 3, 2, 10, 10, 4, 3], [...u32(2), ...u64(1000)]);
  const d = evaluateTxFirewall({ transaction: tx([deploy]), ...RICH, trackedAccounts: [NONCE], policy: { blockAuthorityInit: false } });
  assert.deepEqual(rules(d), ["unquantifiedDebit"]);
  assert.match(d.needsDebitBounds[0].needs, new RegExp(`buffer ${NONCE}`));
});

// REVIEW-T1C-r2 finding 2: Token-2022 TransferCheckedWithFee is a transfer; other extension sub-instructions are unknown.
test("TransferCheckedWithFee counts native-mint lamports; unsupported or short extension instructions are unknown", () => {
  const T22_NATIVE = "9pan9bMn5HatX4EJdBwg9VgCa7Uz5HL8N1m5D3NdXejP";
  const keys = [...KEYS, T22_NATIVE];
  const txk = (ixs) => b64(buildTx({ header: [1, 0, 8], keys, ixs }));
  const withFee = (mintIndex, amount) => ix(T22, [3, mintIndex, 1, 0], [26, 1, ...u64(amount), 9, ...u64(0)]);
  const policy = { maxTotalOutflowLamports: "1000000000", blockAuthorityChanges: false };
  const native = evaluateTxFirewall({ transaction: txk([withFee(11, 2_000_000_000)]), ...RICH, policy });
  assert.equal(native.instructions[0].kind, "tokenTransfer");
  assert.deepEqual(rules(native), ["outflowCap"]);
  assert.equal(native.trackedLamportOutflow, "2000000000");
  const nonNative = evaluateTxFirewall({ transaction: txk([withFee(2, 2_000_000_000)]), ...RICH });
  assert.deepEqual(rules(nonNative), ["tokenOutflow"]);
  assert.equal(evaluateTxFirewall({ transaction: txk([withFee(2, 2_000_000_000)]), ...RICH, policy: { tokenOutflowCaps: { [NONCE]: "2000000000" } } }).verdict, "no_top_level_violation");
  for (const d of [[26, 0], [26, 255], [26, 1, ...u64(5), 9], [30, 0], [27, 1, 2], [44, 0, 0]]) {
    const r = evaluateTxFirewall({ transaction: tx([ix(T22, [3, 1, 0, 0], d)]), ...RICH, policy: { blockAuthorityChanges: false, blockAuthorityInit: false } });
    assert.deepEqual(rules(r), ["unknownDiscriminant"], JSON.stringify(d));
  }
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([ix(T22, [3, 1], [26, 1, ...u64(5), 9, ...u64(0)])]), ...RICH })), ["unknownDiscriminant"]); // 2 of 4 accounts
});

test("Stake Authorize/Withdraw and Token Burn are classified; unknown discriminants block on every recognised program", () => {
  const r = evaluateTxFirewall({ transaction: tx([IX.stakeAuthorize(), IX.stakeWithdraw(7), IX.tokenBurn(9)]), ...RICH, trackedAccounts: [OTHER] });
  assert.deepEqual(r.instructions.map((i) => i.kind), ["stakeAuthorize", "stakeWithdraw", "tokenBurn"]);
  assert.equal(r.instructions[1].sourceAccount, OTHER);
  assert.equal(r.instructions[2].detail.amount, "9");
  assert.deepEqual(r.violations.map((v) => v.rule), ["authorityChange", "tokenBurn", "outflowCap", "tokenOutflow"]);

  const unknowns = [
    // Malformed layouts of recognised tags (REVIEW-T1C finding 6)
    ix(TOKEN, [0], [0]), // InitializeMint with no fields
    ix(TOKEN, [0, 10], [0, 6, ...new Array(32).fill(1), 2]), // bad COption tag
    ix(TOKEN, [0, 1], [3, ...u64(1)]), // Transfer with 2 of 3 accounts
    ix(TOKEN, [0, 1, 0], [6, 2]), // SetAuthority missing the COption
    ix(T22, [0], [35, 1, 2]), // InitializePermanentDelegate without a key
    ix(T22, [0, 0, 4, 0], [29, 1]), // Reallocate with half an extension type
    ix(LOADER, [0, 1, 2, 3, 10, 10, 4, 0], u32(2)), // DeployWithMaxDataLen without max_data_len
    ix(LOADER, [0, 1], [...u32(1), ...u32(0), ...u64(4), 1, 2]), // Write shorter than its length
    ix(SYS, [0], [...u32(0), ...u64(1), ...u64(0), ...decodeBase58(SYS)]), // CreateAccount with 1 account
    ix(SYS, [0, 1], [...u32(9), ...decodeBase58(ME), ...u64(33), ...new Array(80).fill(0)]), // seed over 32 bytes
    ix(STAKE, [3, 0], [...u32(6), 2]), // SetLockup bad option tag
    ix(STAKE, [3], [...u32(4), ...u64(1)]), // Withdraw with 1 account
    ix(CB, [], [2]),
    ix(CB, [], [3, 1, 2, 3]),
    ix(SYS, [0], u32(14)),
    ix(SYS, [0], [2, 0, 0]), // truncated tag
    ix(SYS, [0, 1], u32(2)), // Transfer without lamports
    ix(LOADER, [0], u32(8)),
    ix(STAKE, [0], u32(18)),
    ix(TOKEN, [0], [25]), // Token-2022-only tag on SPL Token
    ix(TOKEN, [0], [255, 1, 2]), // Batch hides inner instructions
    ix(T22, [0], [47]),
    ix(T22, [0], [3, 1, 2]), // Transfer too short
    ix(CB, [], [0]),
  ];
  for (const u of unknowns) {
    const res = evaluateTxFirewall({ transaction: tx([u]), ...RICH, policy: { blockAuthorityChanges: false, blockUnresolvedAlt: false } });
    assert.deepEqual(res.violations.map((v) => v.rule), ["unknownDiscriminant"], `${JSON.stringify(u)}`);
  }
});

test("classifier discriminants follow the program sources", () => {
  const ACCTS = [ME, DEST, OTHER, NONCE, key(5), key(6), key(7), key(8)];
  const c = (programId, data, accounts = ACCTS) => classifyInstruction({ programId, accounts, data: Uint8Array.from(data) }).kind;
  const sys = ["createAccount", "assign", "transfer", "createAccountWithSeed", "advanceNonce", "withdrawNonce", "initializeNonce", "authorizeNonce", "allocate", "allocateWithSeed", "assignWithSeed", "transferWithSeed", "upgradeNonce", "createAccountAllowPrefund"];
  sys.forEach((k, tag) => {
    const data = tag === 3 ? IX.createAccountWithSeed(1).d : [...u32(tag), ...u64(1), ...new Array(128).fill(0)];
    assert.equal(c(SYS, data), k, `system ${tag}`);
  });
  assert.deepEqual([0, 1, 2, 3, 4, 5, 6, 7].map((t) => c(LOADER, [...u32(t), ...new Array(16).fill(0)])), ["loaderInitializeBuffer", "loaderWrite", "loaderDeploy", "programUpgrade", "loaderSetAuthority", "loaderClose", "loaderExtend", "loaderSetAuthorityChecked"]);
  const stake = Array.from({ length: 18 }, (_, t) => c(STAKE, [...u32(t), ...u64(1), ...new Array(160).fill(0)]));
  assert.deepEqual(stake, ["stakeInitialize", "stakeAuthorize", "stakeOther", "stakeSplit", "stakeWithdraw", "stakeOther", "stakeSetLockup", "stakeMerge", "stakeAuthorize", "stakeInitialize", "stakeAuthorize", "stakeAuthorize", "stakeSetLockup", "stakeOther", "stakeOther", "stakeOther", "stakeMove", "stakeMove"]);
  const tok = (p, t) => c(p, [t, ...u64(1), 6, ...new Array(71).fill(0)]);
  assert.deepEqual(Array.from({ length: 25 }, (_, t) => tok(TOKEN, t)), [
    "tokenInitMint", "tokenInitAccount", "tokenInitMultisig", "tokenTransfer", "tokenApprove", "tokenRevoke", "tokenSetAuthority", "tokenOther", "tokenBurn",
    "tokenCloseAccount", "tokenOther", "tokenOther", "tokenTransfer", "tokenApprove", "tokenOther", "tokenBurn", "tokenInitAccount", "tokenOther",
    "tokenInitAccount", "tokenInitMultisig", "tokenInitMint", "tokenOther", "tokenOther", "tokenOther", "tokenOther",
  ]);
  assert.deepEqual([38, 45].map((t) => tok(TOKEN, t)), ["tokenLamportWithdraw", "tokenLamportWithdraw"]);
  // Sub-instruction byte is 1 here: (26, 1) is TransferCheckedWithFee; no other extension is decoded.
  assert.equal(tok(T22, 26), "tokenTransfer");
  assert.deepEqual([27, 28, 30, 33, 34, 36, 37, 39, 40, 41, 42, 43, 44, 46].map((t) => tok(T22, t)), new Array(14).fill("unknownDiscriminant"));
  assert.deepEqual([25, 29, 31, 32, 35].map((t) => tok(T22, t)), ["tokenAuthorityInit", "tokenReallocate", "tokenCreateNativeMint", "tokenOther", "tokenAuthorityInit"]);
  assert.deepEqual([25, 29, 31, 32, 35, 47, 255].map((t) => tok(TOKEN, t)), new Array(7).fill("unknownDiscriminant"));
  assert.equal(c(CB, [2, 0, 0, 0, 0]), "computeBudget");
  assert.equal(c(OTHER, [1, 2, 3]), "opaqueProgram");
  // CreateAccountAllowPrefund is funded by account 1 when it moves lamports.
  const prefund = [...u32(13), ...u64(5), ...u64(0), ...decodeBase58(SYS)];
  assert.equal(classifyInstruction({ programId: SYS, accounts: [DEST, ME], data: Uint8Array.from(prefund) }).source, ME);
  assert.equal(c(SYS, prefund, [DEST]), "unknownDiscriminant");
});

test("allowlist, unresolved lookup tables and v0 resolution", () => {
  const allow = { enforceAllowlist: true, allowedPrograms: [SYS], maxTotalOutflowLamports: "10" };
  const r = evaluateTxFirewall({ transaction: tx([IX.transfer(5), IX.tokenBurn(1)]), ...RICH, policy: allow });
  assert.deepEqual(r.violations.map((v) => v.rule), ["programNotAllowed", "tokenBurn", "tokenOutflow"]);
  // The default allowlist is the six decoded programs, so any other program blocks unless opted out.
  const opaque = tx([{ p: 3, a: [0], d: Uint8Array.from([1]) }]);
  assert.deepEqual(evaluateTxFirewall({ transaction: opaque, ...RICH }).violations.map((v) => v.rule), ["programNotAllowed"]);
  assert.equal(evaluateTxFirewall({ transaction: opaque, ...RICH, policy: { enforceAllowlist: false } }).verdict, "no_top_level_violation");

  // v0: the transfer destination and a funding source live in a lookup table.
  const ALT = key(50);
  const v0 = (alts) =>
    evaluateTxFirewall({
      transaction: b64(buildTx({ version: "v0", header: HEADER, keys: KEYS, ixs: [ix(SYS, [11, 0], [...u32(2), ...u64(5)]), ix(SYS, [12, 1], [...u32(2), ...u64(7)])], lookups: [{ key: ALT, w: [3, 4], r: [] }] })),
      ...RICH,
      trackedAccounts: [key(70)],
      policy: { maxTotalOutflowLamports: "100", blockUnresolvedAlt: false },
      addressLookupTables: alts,
    });
  const unresolved = v0(undefined);
  assert.equal(unresolved.altResolved, false, JSON.stringify(unresolved.errors));
  assert.deepEqual(unresolved.violations.map((v) => v.rule), ["unresolvedDebitSource"]);
  const resolved = v0({ [ALT]: [key(60), key(61), key(62), key(70), key(71)] });
  assert.equal(resolved.altResolved, true);
  assert.deepEqual(resolved.instructions.map((i) => i.sourceAccount), [key(70), key(71)]);
  assert.equal(resolved.trackedLamportOutflow, "5");
  assert.deepEqual(resolved.otherAccountOutflows, [{ index: 1, account: key(71), lamports: "7" }]);
  assert.equal(resolved.verdict, "no_top_level_violation");
  // Out-of-range lookup index, and a loaded key duplicating a static key (Agave rejects both).
  assert.equal(v0({ [ALT]: [key(60)] }).inputError, true);
  assert.match(v0({ [ALT]: [key(60), key(61), key(62), ME, key(71)] }).errors[0], /duplicate account key/);
});

test("malformed framing fails closed", () => {
  const good = buildTx({ header: HEADER, keys: KEYS, ixs: [IX.transfer(1)] });
  const bad = {
    trailing: Uint8Array.from([...good, 0]),
    truncated: good.subarray(0, good.length - 1),
    nonCanonicalSigCount: Uint8Array.from([0x81, 0x00, ...good.subarray(1)]),
    sigCountMismatch: buildTx({ header: HEADER, keys: KEYS, ixs: [IX.transfer(1)], sigCount: 2 }),
    programIsFeePayer: buildTx({ header: HEADER, keys: KEYS, ixs: [{ p: 0, a: [], d: Uint8Array.from([0]) }] }),
    programOutOfRange: buildTx({ header: HEADER, keys: KEYS, ixs: [{ p: 40, a: [], d: Uint8Array.from([0]) }] }),
    accountOutOfRange: buildTx({ header: HEADER, keys: KEYS, ixs: [ix(SYS, [0, 99], [...u32(2), ...u64(1)])] }),
    duplicateKeys: buildTx({ header: HEADER, keys: [...KEYS, ME], ixs: [] }),
    noWritablePayer: buildTx({ header: [1, 1, 0], keys: KEYS, ixs: [] }),
    headerOverflow: buildTx({ header: [1, 0, 11], keys: KEYS, ixs: [] }),
    emptyLookup: buildTx({ version: "v0", header: HEADER, keys: KEYS, ixs: [], lookups: [{ key: key(50), w: [], r: [] }] }),
    version1Message: Uint8Array.from([1, ...new Array(64).fill(0), 0x81, 1, 0, 0]),
    version1Framing: Uint8Array.from([0x81, 1, 0, 0]),
  };
  for (const [name, bytes] of Object.entries(bad)) {
    const r = evaluateTxFirewall({ transaction: b64(bytes), ...RICH });
    assert.equal(r.verdict, "block", name);
    assert.equal(r.inputError, true, name);
    assert.match(r.errors[0], /^malformed transaction/, name);
  }
  // signer must actually sign
  const r = evaluateTxFirewall({ transaction: b64(good), signer: DEST });
  assert.match(r.errors[0], /does not sign/);
});

test("decodeAddressLookupTable reads the 56-byte header layout and rejects malformed accounts", () => {
  const data = new Uint8Array(56 + 64);
  data[0] = 1;
  data.set(decodeBase58(ME), 56);
  data.set(decodeBase58(OTHER), 88);
  assert.deepEqual(decodeAddressLookupTable(data), [ME, OTHER]);
  assert.throws(() => decodeAddressLookupTable(data.subarray(0, 100)), TxDecodeError);
  assert.throws(() => decodeAddressLookupTable(new Uint8Array(56)), TxDecodeError);
});

// ============================================================================
// 5. Input-size contract (REVIEW finding 9)
// ============================================================================

test("input bounds: sizes, collections, u64 decimal strings and unknown keys are rejected before decoding", () => {
  const t = tx([IX.transfer(1)]);
  const errs = (input) => validateFirewallInput(input).errors ?? [];
  assert.equal(validateFirewallInput({ transaction: t }).ok, true);
  assert.match(errs({ transaction: "A".repeat(2804) })[0], /limit is 2800/);
  assert.match(errs({ transaction: "a".repeat(4098), encoding: "hex" })[0], /limit is 4096/);
  assert.match(errs({ transaction: t, encoding: "utf8" })[0], /encoding/);
  const tables = Object.fromEntries(Array.from({ length: 17 }, (_, i) => [key(100 + i), [ME]]));
  assert.match(errs({ transaction: t, addressLookupTables: tables })[0], /limit is 16/);
  assert.match(errs({ transaction: t, addressLookupTables: { [key(100)]: new Array(257).fill(ME) } })[0], /limit is 256/);
  assert.match(errs({ transaction: t, addressLookupTables: { [key(100)]: ["not-a-key"] } })[0], /32-byte/);
  assert.match(errs({ transaction: t, policy: { allowedPrograms: new Array(65).fill(SYS) } })[0], /limit is 64/);
  assert.match(errs({ transaction: t, trackedAccounts: new Array(17).fill(ME) })[0], /limit is 16/);
  assert.equal(validateFirewallInput({ transaction: t, signerBalanceLamports: "18446744073709551615" }).ok, true);
  assert.match(errs({ transaction: t, signerBalanceLamports: "18446744073709551616" })[0], /2\^64-1/);
  assert.match(errs({ transaction: t, signerBalanceLamports: "1".repeat(21) })[0], /2\^64-1/);
  assert.match(errs({ transaction: t, signerBalanceLamports: -1 })[0], /2\^64-1/);
  assert.match(errs({ transaction: t, signerBalanceLamports: 2 ** 60 })[0], /2\^64-1/);
  assert.match(errs({ transaction: t, policy: { maxTotalOutflowLamports: "1e9" } })[0], /2\^64-1/);
  assert.match(errs({ transaction: t, policy: { blockAuthorityChange: false } })[0], /unknown policy field/);
  assert.match(errs({ transaction: t, policy: { blockNonceWithAdmin: false } })[0], /always on/);
  assert.match(errs({ transaction: t, policy: { blockUnknownDiscriminants: false } })[0], /always on/);
  assert.equal(validateFirewallInput({ transaction: t, policy: { blockNonceWithAdmin: true } }).ok, true);
  assert.match(errs({ transaction: t, resolveAltsViaRpc: true })[0], /not supported/);
  assert.match(errs({ transaction: t, extra: 1 })[0], /unknown field/);
  assert.match(errs({ transaction: t, policy: { enforceAllowlist: "yes" } })[0], /boolean/);
  assert.equal(validateFirewallInput({ transaction: t, debitBounds: { 0: "5", 12: 7 } }).ok, true);
  assert.match(errs({ transaction: t, debitBounds: { x: "5" } })[0], /instruction index/);
  assert.match(errs({ transaction: t, debitBounds: { 0: "-1" } })[0], /2\^64-1/);
  assert.match(errs({ transaction: t, debitBounds: [] })[0], /debitBounds must be an object/);
  assert.match(errs({ transaction: t, debitBounds: Object.fromEntries(Array.from({ length: 65 }, (_, i) => [i, "1"])) })[0], /limit is 64/);
  assert.match(errs({ transaction: t, addressLookupTables: JSON.parse(`{"__proto__": ["${ME}"]}`) })[0], /not a 32-byte/);
  // Decoded bytes over 2048 are rejected even if the string fits.
  assert.throws(() => decodeTxString(Buffer.alloc(2049).toString("base64"), "base64"), /limit is 2048/);
  assert.throws(() => decodeTxString("AAAA====", "base64"), TxDecodeError);
  assert.equal(FIREWALL_DEFAULT_POLICY.minRentFloorLamports, "890880");
  assert.match(errs({ transaction: t, policy: { tokenOutflowCaps: [] } })[0], /tokenOutflowCaps must be an object/);
  assert.match(errs({ transaction: t, policy: { tokenOutflowCaps: { nope: "1" } } })[0], /not a 32-byte/);
  assert.match(errs({ transaction: t, policy: { tokenOutflowCaps: { [ME]: "-1" } } })[0], /2\^64-1/);
  assert.match(errs({ transaction: t, policy: { tokenOutflowCaps: Object.fromEntries(Array.from({ length: 17 }, (_, i) => [key(100 + i), "1"])) } })[0], /limit is 16/);
  assert.match(errs({ transaction: t, policy: { maxFeeLamports: "x" } })[0], /2\^64-1/);
});

test("contract: response shapes for no_top_level_violation and block", () => {
  const pass = evaluateTxFirewall({ transaction: tx([IX.cuPrice(), IX.transfer(1)]), ...RICH, policy: { maxTotalOutflowLamports: "10" } });
  for (const k of ["ok", "verdict", "summary", "version", "signatureCount", "signer", "isDurableNonceTx", "altResolved", "resolvedAccountCount", "signerLamportOutflow", "otherAccountOutflows", "needsDebitBounds", "instructions", "violations", "leanSnippet", "proven", "trusted"]) {
    assert.ok(k in pass, `missing ${k}`);
  }
  assert.equal(pass.verdict, "no_top_level_violation");
  assert.match(pass.summary, /top-level instructions; CPI inner instructions are not inspected/);
  assert.doesNotMatch(JSON.stringify(pass), /"safe"/);
  for (const i of pass.instructions) for (const k of ["index", "programId", "sourceAccount", "kind", "lamportsOut", "flags"]) assert.ok(k in i);
  const block = evaluateTxFirewall({ transaction: tx([IX.transfer(11)]), ...RICH, policy: { maxTotalOutflowLamports: "10" } });
  assert.equal(block.verdict, "block");
  assert.equal(block.summary, "Blocked by 1 firewall rule(s) in top-level instructions.");
  for (const v of block.violations) for (const k of ["rule", "severity", "theorem", "detail"]) assert.ok(k in v);
  assert.doesNotThrow(() => JSON.stringify(block));
});

// ============================================================================
// 6. Lean kernel: emitted snippets and mutations
// ============================================================================

test("emitted leanSnippet compiles for both an allowed and a blocked real transaction", () => {
  const legacy = MAINNET.transactions.find((t) => t.version === "legacy");
  const allowed = evaluateTxFirewall({ transaction: legacy.raw, ...RICH, policy: { maxTotalOutflowLamports: "1000000000", enforceAllowlist: false } });
  const blocked = evaluateTxFirewall({ transaction: tx([IX.advanceNonce(), IX.tokenSetAuthority(), IX.createAccount(5)]), ...RICH });
  assert.equal(allowed.ok, true);
  assert.equal(blocked.ok, false);
  for (const [label, r] of [["allowed", allowed], ["blocked", blocked]]) {
    const res = runLean(r.leanSnippet, `snippet-${label}`);
    assert.equal(res.status, 0, `${label} snippet failed:\n${res.stdout}\n${res.stderr}`);
  }
});

test("mutation sample: each weakened definition fails at its named public theorem", () => {
  const fw = fs.readFileSync(path.join(PKG_ROOT, "AgentGuard", "Firewall.lean"), "utf8");
  const wf = fs.readFileSync(path.join(PKG_ROOT, "AgentGuard", "WireFormat.lean"), "utf8");
  const errorLines = (out) => [...out.matchAll(/\.lean:(\d+):\d+: error/g)].map((m) => Number(m[1]));
  // Line range of a top-level declaration: from its header to the line before the next one.
  const declRange = (src, theorem) => {
    const lines = src.split("\n");
    const start = lines.findIndex((l) => l.startsWith(`theorem ${theorem} `)) + 1;
    assert.ok(start > 0, `theorem ${theorem} not found`);
    let end = start;
    while (end < lines.length && !/^(theorem|private theorem|def|end|instance|structure|inductive) /.test(lines[end])) end++;
    return [start, end];
  };

  // Positive control: the unmodified sources compile with no error in the same harness.
  for (const [label, src] of [["fw", fw], ["wf", wf]]) {
    const res = runLean(src, `orig-${label}`);
    assert.equal(res.status, 0, `original ${label} must compile:\n${res.stdout}${res.stderr}`);
  }

  const mutations = [
    ["drop stake SetLockup from authority changes", fw, "| .stakeAuthorize | .stakeSetLockup\n", "| .stakeAuthorize\n", "authority_operations_blocked"],
    ["drop stake Split from authority changes", fw, "| .stakeSplit | .tokenSetAuthority => true", "| .tokenSetAuthority => true", "authority_operations_blocked"],
    ["drop prefund creation from authority changes", fw, "| .assignWithSeed | .createAccountAllowPrefund\n  | .loaderSetAuthority", "| .assignWithSeed\n  | .loaderSetAuthority", "authority_operations_blocked"],
    ["drop loader Upgrade from debits", fw, "| .loaderDeploy | .programUpgrade | .loaderClose", "| .loaderDeploy | .loaderClose", "allowed_debit_within_cap"],
    ["account init on a pre-existing account no longer an authority init", fw, "  | .tokenInitMint | .tokenInitAccount | .tokenInitMultisig | .tokenAuthorityInit => true", "  | .tokenInitMint | .tokenInitMultisig | .tokenAuthorityInit => true", "authority_operations_blocked"],
    ["drop stake Merge from debits", fw, "| .stakeSplit | .stakeMerge | .stakeMove", "| .stakeSplit | .stakeMove", "allowed_debit_within_cap"],
    ["drop the unquantified-debit rule", fw, "(if ∃ ix ∈ ixs, counts (trackedAccounts tx) ix ∧ ix.lamports = none\n    then [Rule.unquantifiedDebit] else [])", "([] : List Rule)", "allowed_debit_within_cap"],
    ["drop unknown-discriminant rule", fw, "(if ∃ ix ∈ ixs, ix.kind = .unknownDiscriminant then [Rule.unknownDiscriminant] else [])", "([] : List Rule)", "unknown_discriminant_blocked"],
    ["gate nonce rule behind a policy flag", fw, "(if (∃ ix ∈ ixs, ix.kind = .advanceNonce) ∧", "(if p.blockAuthorityChanges = true ∧ (∃ ix ∈ ixs, ix.kind = .advanceNonce) ∧", "durable_nonce_with_admin_blocked"],
    ["rent floor without the 890880 minimum", fw, "def rentFloor (p : FirewallPolicy) : Nat := max p.minRentFloorLamports rentExemptMinLamports", "def rentFloor (p : FirewallPolicy) : Nat := p.minRentFloorLamports", "allowed_outflow_within_cap"],
    ["outflow discounted per instruction", fw, "def ownedOutflow (tx : DecodedTx) : Nat := outflowFrom (trackedAccounts tx) tx.instructions", "def ownedOutflow (tx : DecodedTx) : Nat := outflowFrom (trackedAccounts tx) tx.instructions - tx.instructions.length", "adding_instructions_never_unblocks"],
    ["compact-u16 accepts alias bytes", wf, "if b1 = 0 then none", "if False then none", "compact_u16_canonical"],
    ["v0 prefix accepts version 1", wf, "  else if b0 = 128 then some .v0", "  else if b0 ≤ 129 then some .v0", "message_version_dispatch_sound"],
  ];
  for (const [name, src, from, to, theorem] of mutations) {
    assert.equal(src.split(from).length, 2, `mutation anchor must occur once for "${name}"`);
    const mutant = src.replace(from, to);
    const res = runLean(mutant, `mut-${theorem}`);
    const out = res.stdout + res.stderr;
    assert.notEqual(res.status, 0, `Lean accepted mutation "${name}"`);
    assert.doesNotMatch(out, /unexpected token|unexpected end of input|expected term|unknown package|ENOENT|could not resolve/i, `"${name}" is a syntax or infrastructure failure:\n${out}`);
    const [lo, hi] = declRange(mutant, theorem);
    const lines = errorLines(out);
    assert.ok(lines.some((l) => l >= lo && l <= hi), `"${name}" must fail inside ${theorem} (lines ${lo}-${hi}); errors at ${lines.join(", ")}`);
  }
});

// ============================================================================
// 7. CLI smoke and stdio MCP
// ============================================================================

test("CLI firewall exits 0 on a clean transaction and 1 on a blocked one", () => {
  const clean = spawnSync(process.execPath, [BIN_PATH, "firewall", tx([IX.transfer(1)]), "--balance", "100000000000", "--max-outflow", "10", "--json"], { encoding: "utf8" });
  assert.equal(clean.status, 0, clean.stderr);
  assert.equal(JSON.parse(clean.stdout).verdict, "no_top_level_violation");

  const blocked = spawnSync(process.execPath, [BIN_PATH, "firewall", tx([IX.createAccount(2_000_000_000)]), "--balance", "100000000000", "--max-outflow", "1000000000"], { encoding: "utf8" });
  assert.equal(blocked.status, 1);
  assert.match(blocked.stderr, /BLOCK \[outflowCap\]/);
  assert.match(blocked.stdout, /#0 createAccount/);

  const human = spawnSync(process.execPath, [BIN_PATH, "firewall", tx([IX.transfer(1)]), "--balance", "100000000000", "--max-outflow", "10"], { encoding: "utf8" });
  assert.match(human.stdout, /PASS No policy violation found in top-level instructions/);

  const bad = spawnSync(process.execPath, [BIN_PATH, "firewall", "!!!"], { encoding: "utf8" });
  assert.equal(bad.status, 1);
});

test("stdio MCP check_transaction_firewall returns the same verdict as the library", async () => {
  const child = spawn(process.execPath, [BIN_PATH, "mcp"], { stdio: ["pipe", "pipe", "pipe"] });
  let buf = "";
  const lines = [];
  child.stdout.on("data", (c) => {
    buf += c.toString("utf8");
    let nl;
    while ((nl = buf.indexOf("\n")) !== -1) {
      lines.push(JSON.parse(buf.slice(0, nl)));
      buf = buf.slice(nl + 1);
    }
  });
  const t = tx([IX.advanceNonce(), IX.upgrade()]);
  child.stdin.write(JSON.stringify({ jsonrpc: "2.0", id: 1, method: "tools/list" }) + "\n");
  child.stdin.write(JSON.stringify({ jsonrpc: "2.0", id: 2, method: "tools/call", params: { name: "check_transaction_firewall", arguments: { transaction: t, ...RICH } } }) + "\n");
  child.stdin.write(JSON.stringify({ jsonrpc: "2.0", id: 3, method: "tools/call", params: { name: "check_transaction_firewall", arguments: { transaction: t, policy: { nope: 1 } } } }) + "\n");
  child.stdin.end();
  await new Promise((resolve) => child.on("close", resolve));

  const tool = lines[0].result.tools.find((x) => x.name === "check_transaction_firewall");
  assert.match(tool.description, /top-level instructions only, CPI inner instructions are not inspected/);
  const res = lines[1].result.structuredContent;
  assert.deepEqual(res.violations.map((v) => v.rule), evaluateTxFirewall({ transaction: t, ...RICH }).violations.map((v) => v.rule));
  assert.ok(res.violations.some((v) => v.rule === "nonceWithAdmin"));
  assert.equal(lines[1].result.isError, false);
  assert.equal(lines[2].result.isError, true);
});

// ============================================================================
// 8. External audit 9 Dec, item 5: wallet drains the default policy let through
// ============================================================================

const USDC = "EPjFWdd5AufqSSqeM2qN1xzybapC7G4wEGGkZwyTDt1v";
const U64_MAX = 2n ** 64n - 1n;
const KEYS_USDC = [...KEYS, USDC]; // USDC at index 11
const txu = (ixs, header = [1, 0, 8]) => b64(buildTx({ header, keys: KEYS_USDC, ixs }));
const transferChecked = (amount) => ix(TOKEN, [3, 11, 1, 0], [12, ...u64(amount), 6]); // source NONCE, owner ME
const caps = (amount) => ({ tokenOutflowCaps: { [USDC]: amount } });

test("audit 5a: TransferChecked of u64::MAX of a non-native mint blocks unless that mint is capped", () => {
  const drain = evaluateTxFirewall({ transaction: txu([transferChecked(U64_MAX)]), ...RICH });
  assert.equal(drain.verdict, "block");
  assert.deepEqual(rules(drain), ["tokenOutflow"]);
  assert.equal(drain.violations[0].theorem, null);
  assert.deepEqual(drain.tokenOutflows, [{ index: 0, kind: "tokenTransfer", mint: USDC, amount: U64_MAX.toString() }]);
  // A named mint passes up to its cap, counted across instructions.
  assert.equal(evaluateTxFirewall({ transaction: txu([transferChecked(1_000_000)]), ...RICH, policy: caps("1000000") }).verdict, "no_top_level_violation");
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: txu([transferChecked(600_000), transferChecked(400_001)]), ...RICH, policy: caps("1000000") })), ["tokenOutflow"]);
  // Someone else's tokens (owner OTHER, source DEST) are not the signer's outflow.
  const foreign = ix(TOKEN, [1, 11, 2, 3], [12, ...u64(U64_MAX), 6]);
  assert.equal(evaluateTxFirewall({ transaction: txu([foreign]), ...RICH }).verdict, "no_top_level_violation");
  // Native-mint TransferChecked stays under the lamport cap only.
  const keys = [...KEYS, WSOL];
  const native = evaluateTxFirewall({ transaction: b64(buildTx({ header: [1, 0, 8], keys, ixs: [IXD.tokenTransferChecked(5, 11)] })), ...RICH, policy: { maxTotalOutflowLamports: "5" } });
  assert.equal(native.verdict, "no_top_level_violation", JSON.stringify(rules(native)));
});

test("audit 5a: plain Transfer and Approve name no mint, so they block; Approve, Burn and owner handover count with their flags off", () => {
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([IXD.tokenTransfer(1)]), ...RICH })), ["outflowCap", "tokenOutflow"]);
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([IXD.tokenTransfer(1)]), ...RICH, policy: { maxTotalOutflowLamports: "10" } })), ["tokenOutflow"]);
  const OFF = { blockTokenApprovals: false, blockTokenBurns: false, blockAuthorityChanges: false };
  const approve = ix(TOKEN, [3, 1, 0], [4, ...u64(5)]);
  const approveChecked = ix(TOKEN, [3, 11, 1, 0], [13, ...u64(U64_MAX), 6]);
  const burnChecked = ix(TOKEN, [3, 11, 0], [15, ...u64(U64_MAX), 6]);
  const handover = ix(TOKEN, [3, 0], [6, 2, 1, ...decodeBase58(OTHER)]); // AccountOwner -> OTHER
  for (const [name, instr] of [["approve", approve], ["approveChecked", approveChecked], ["burnChecked", burnChecked], ["setAuthority owner", handover]]) {
    assert.deepEqual(rules(evaluateTxFirewall({ transaction: txu([instr]), ...RICH, policy: OFF })), ["tokenOutflow"], name);
  }
  assert.equal(evaluateTxFirewall({ transaction: txu([burnChecked]), ...RICH, policy: { ...OFF, ...caps(U64_MAX.toString()) } }).verdict, "no_top_level_violation");
  // CloseAccount to a foreign destination: blocked by default, and still needs a bound with closes on.
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([IXD.tokenClose()]), ...RICH })), ["unquantifiedDebit", "closeAccount"]);
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([IXD.tokenClose()]), ...RICH, policy: CLOSES_OK })), ["unquantifiedDebit"]);
});

test("audit 5b: a ~9.8 SOL priority fee from a 10 SOL signer blocks on the fee cap", () => {
  const limit = ix(CB, [], [2, ...u32(1_400_000)]);
  const price = (micro) => ix(CB, [], [3, ...u64(micro)]);
  const ten = { signerBalanceLamports: "10000000000" };
  const drain = evaluateTxFirewall({ transaction: tx([limit, price(7_000_000_000)]), ...ten });
  assert.deepEqual(rules(drain), ["feeCap"]);
  assert.equal(drain.feeLamports, "9800005000");
  // A normal priority fee passes; with no limit set the 1.4M-unit maximum is assumed.
  assert.equal(evaluateTxFirewall({ transaction: tx([limit, price(1000)]), ...ten }).verdict, "no_top_level_violation");
  assert.equal(evaluateTxFirewall({ transaction: tx([price(1000)]), ...ten }).feeLamports, "6400");
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([price(1000)]), ...ten, policy: { maxFeeLamports: "6399" } })), ["feeCap"]);
  // Fee plus outflow may not take the signer below the rent floor.
  const tight = evaluateTxFirewall({ transaction: tx([IX.transfer(1000), price(1000)]), signerBalanceLamports: String(890880 + 1000 + 6399), policy: { maxTotalOutflowLamports: "1000" } });
  assert.deepEqual(rules(tight), ["feeCap"]);
});

test("audit 5c: with no signer given, every signer of the message is protected", () => {
  // ME (fee payer) and DEST both sign; DEST sends 5 SOL to OTHER.
  const t = tx([ix(SYS, [1, 3], [...u32(2), ...u64(5_000_000_000)])], { header: [2, 0, 7] });
  const omitted = evaluateTxFirewall({ transaction: t, ...RICH });
  assert.deepEqual(rules(omitted), ["outflowCap"]);
  assert.deepEqual(omitted.trackedAccounts, [ME, DEST]);
  // Naming a signer protects only that signer (and trackedAccounts), as before.
  assert.equal(evaluateTxFirewall({ transaction: t, ...RICH, signer: ME }).verdict, "no_top_level_violation");
});

test("audit 5d: Allocate, AllocateWithSeed, Assign and AssignWithSeed on a protected account always block", () => {
  const allocate = ix(SYS, [0], [...u32(8), ...u64(1)]);
  const ALL_OFF_POLICY = { blockAuthorityChanges: false, blockAuthorityInit: false, blockProgramUpgrades: false };
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([allocate]), ...RICH })), ["signerAccountReshape"]);
  assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([AUTH.assign()]), ...RICH, policy: ALL_OFF_POLICY })), ["signerAccountReshape"]);
  const seeded = (tag) => ix(SYS, [0, 0], [...u32(tag), ...decodeBase58(ME), ...u64(4), 1, 2, 3, 4, ...(tag === 9 ? u64(10) : []), ...decodeBase58(OTHER)]);
  for (const tag of [9, 10]) assert.deepEqual(rules(evaluateTxFirewall({ transaction: tx([seeded(tag)]), ...RICH, policy: ALL_OFF_POLICY })), ["signerAccountReshape"], `tag ${tag}`);
  // Allocate on an account that is not protected is not this rule's business.
  assert.equal(evaluateTxFirewall({ transaction: tx([ix(SYS, [1], [...u32(8), ...u64(1)])]), ...RICH }).verdict, "no_top_level_violation");
});
