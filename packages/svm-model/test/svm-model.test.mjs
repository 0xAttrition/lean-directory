import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  SOLANA_ACCOUNT_OVERHEAD_BYTES,
  LAMPORTS_PER_BYTE_YEAR,
  EXEMPTION_THRESHOLD_YEARS,
  LEAN_TOOLCHAIN,
  rentExemptMinimum,
  simulateTransfer,
  simulateMutateData,
  checkCpiPrivilege,
  SVM_THEOREMS,
} from "../src/index.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PKG_ROOT = path.resolve(__dirname, "..");

function resolveElanBinDir() {
  const candidates = [
    process.env.ELAN_BIN,
    path.join(os.homedir(), ".elan", "bin"),
  ].filter(Boolean);

  for (const dir of candidates) {
    if (fs.existsSync(dir)) {
      return dir;
    }
  }
  return null;
}

function resolveLakeBinary() {
  const ext = process.platform === "win32" ? ".exe" : "";
  const elanDir = resolveElanBinDir();
  if (process.env.LAKE_BIN && fs.existsSync(process.env.LAKE_BIN)) {
    return process.env.LAKE_BIN;
  }
  if (elanDir) {
    const candidate = path.join(elanDir, `lake${ext}`);
    if (fs.existsSync(candidate)) {
      return candidate;
    }
  }
  return "lake";
}

function leanEnv() {
  const elanDir = resolveElanBinDir();
  if (!elanDir) {
    return { ...process.env };
  }
  const sep = process.platform === "win32" ? ";" : ":";
  return {
    ...process.env,
    PATH: `${elanDir}${sep}${process.env.PATH ?? ""}`,
  };
}

function listLeanFiles(dir) {
  const out = [];
  for (const entry of fs.readdirSync(dir, { withFileTypes: true })) {
    if (entry.name === ".lake" || entry.name === "node_modules") {
      continue;
    }
    const full = path.join(dir, entry.name);
    if (entry.isDirectory()) {
      out.push(...listLeanFiles(full));
    } else if (entry.isFile() && entry.name.endsWith(".lean")) {
      out.push(full);
    }
  }
  return out.sort();
}

function makeAccount(overrides = {}) {
  return {
    pubkey: 1,
    owner: 100,
    lamports: 5_000_000n,
    dataLen: 0n,
    dataHash: 0n,
    executable: false,
    isSigner: true,
    isWritable: true,
    ...overrides,
  };
}

test("Solana mainnet rent constants match Agave parameters", () => {
  assert.equal(SOLANA_ACCOUNT_OVERHEAD_BYTES, 128n);
  assert.equal(LAMPORTS_PER_BYTE_YEAR, 3480n);
  assert.equal(EXEMPTION_THRESHOLD_YEARS, 2n);
});

test("rentExemptMinimum matches exact Solana mainnet values for 0B, 82B SPL Mint, and 165B SPL Token Account", () => {
  assert.equal(rentExemptMinimum(0), 890_880n);
  assert.equal(rentExemptMinimum(0n), 890_880n);
  assert.equal(rentExemptMinimum(82), 1_461_600n);
  assert.equal(rentExemptMinimum(165), 2_039_280n);
});

test("rentExemptMinimum is strictly monotonic and rejects invalid data lengths", () => {
  assert.ok(rentExemptMinimum(0) < rentExemptMinimum(82));
  assert.ok(rentExemptMinimum(82) < rentExemptMinimum(165));
  assert.ok(rentExemptMinimum(165) < rentExemptMinimum(1024));
  assert.throws(() => rentExemptMinimum(-1), RangeError);
  assert.throws(() => rentExemptMinimum(-1n), RangeError);
  assert.throws(() => rentExemptMinimum(1.5), TypeError);
});

test("simulateTransfer conserves total lamports and preserves input immutability", () => {
  const from = makeAccount({ pubkey: 1, owner: 11, lamports: 2_000_000n });
  const to = makeAccount({ pubkey: 2, owner: 22, lamports: 890_880n, isSigner: false });

  const res = simulateTransfer(from, to, 11, 500_000n);
  assert.equal(res.ok, true);
  assert.equal(res.from.lamports, 1_500_000n);
  assert.equal(res.to.lamports, 1_390_880n);
  assert.equal(res.totalLamportsBefore, 2_890_880n);
  assert.equal(res.totalLamportsAfter, 2_890_880n);
  assert.equal(res.from.lamports + res.to.lamports, from.lamports + to.lamports);
  assert.equal(from.lamports, 2_000_000n);
  assert.equal(to.lamports, 890_880n);
});

test("simulateTransfer rejects debit by a non-owner program", () => {
  const from = makeAccount({ owner: 11 });
  const to = makeAccount({ pubkey: 2, owner: 22, isSigner: false });

  const res = simulateTransfer(from, to, 99, 100n);
  assert.equal(res.ok, false);
  assert.equal(res.code, "OWNER_MISMATCH");
  assert.equal(res.theorem, "SvmModel.Execution.transfer_requires_owner");
});

test("simulateTransfer rejects unsigned source account", () => {
  const from = makeAccount({ owner: 11, isSigner: false });
  const to = makeAccount({ pubkey: 2, owner: 22, isSigner: false });

  const res = simulateTransfer(from, to, 11, 100n);
  assert.equal(res.ok, false);
  assert.equal(res.code, "MISSING_SIGNER");
  assert.equal(res.theorem, "SvmModel.Execution.transfer_requires_signer");
});

test("simulateTransfer rejects read-only source or destination account", () => {
  const roFrom = makeAccount({ owner: 11, isWritable: false });
  const rwTo = makeAccount({ pubkey: 2, owner: 22, isSigner: false, isWritable: true });
  const resFrom = simulateTransfer(roFrom, rwTo, 11, 100n);
  assert.equal(resFrom.ok, false);
  assert.equal(resFrom.code, "SOURCE_READONLY");
  assert.equal(resFrom.theorem, "SvmModel.Execution.transfer_requires_writable");

  const rwFrom = makeAccount({ owner: 11, isWritable: true });
  const roTo = makeAccount({ pubkey: 2, owner: 22, isSigner: false, isWritable: false });
  const resTo = simulateTransfer(rwFrom, roTo, 11, 100n);
  assert.equal(resTo.ok, false);
  assert.equal(resTo.code, "DEST_READONLY");
  assert.equal(resTo.theorem, "SvmModel.Execution.transfer_requires_writable");
});

test("simulateTransfer rejects executable source or destination account", () => {
  const execFrom = makeAccount({ owner: 11, executable: true });
  const normalTo = makeAccount({ pubkey: 2, owner: 22, isSigner: false });
  const resFrom = simulateTransfer(execFrom, normalTo, 11, 100n);
  assert.equal(resFrom.ok, false);
  assert.equal(resFrom.code, "SOURCE_EXECUTABLE");
  assert.equal(resFrom.theorem, "SvmModel.Execution.transfer_rejects_executable");

  const normalFrom = makeAccount({ owner: 11, executable: false });
  const execTo = makeAccount({ pubkey: 2, owner: 22, isSigner: false, executable: true });
  const resTo = simulateTransfer(normalFrom, execTo, 11, 100n);
  assert.equal(resTo.ok, false);
  assert.equal(resTo.code, "DEST_EXECUTABLE");
  assert.equal(resTo.theorem, "SvmModel.Execution.transfer_rejects_executable");
});

test("simulateTransfer rejects overdraft beyond source balance", () => {
  const from = makeAccount({ owner: 11, lamports: 1_000n });
  const to = makeAccount({ pubkey: 2, owner: 22, isSigner: false });

  const res = simulateTransfer(from, to, 11, 1_001n);
  assert.equal(res.ok, false);
  assert.equal(res.code, "INSUFFICIENT_FUNDS");
  assert.equal(res.theorem, "SvmModel.Execution.transfer_rejects_overdraft");
});

test("simulateMutateData enforces owner, writable, and non-executable guards", () => {
  const acct = makeAccount({ owner: 11, lamports: 1_461_600n, dataLen: 82n, dataHash: 1n });

  const okRes = simulateMutateData(acct, 11, 165n, 2n);
  assert.equal(okRes.ok, true);
  assert.equal(okRes.account.dataLen, 165n);
  assert.equal(okRes.account.dataHash, 2n);
  assert.equal(okRes.account.lamports, 1_461_600n);

  const badOwner = simulateMutateData(acct, 99, 165n, 2n);
  assert.equal(badOwner.ok, false);
  assert.equal(badOwner.theorem, "SvmModel.Execution.non_owner_cannot_mutate_data");

  const readOnly = simulateMutateData(makeAccount({ owner: 11, isWritable: false }), 11, 82n, 3n);
  assert.equal(readOnly.ok, false);
  assert.equal(readOnly.theorem, "SvmModel.Execution.readonly_account_immutable");

  const exec = simulateMutateData(makeAccount({ owner: 11, executable: true }), 11, 82n, 3n);
  assert.equal(exec.ok, false);
  assert.equal(exec.theorem, "SvmModel.Execution.executable_account_immutable");
});

test("checkCpiPrivilege rejects signer escalation", () => {
  const res = checkCpiPrivilege(
    { pubkey: 7, isSigner: false, isWritable: true },
    { pubkey: 7, isSigner: true, isWritable: true },
  );
  assert.equal(res.ok, false);
  assert.equal(res.code, "SIGNER_ESCALATION");
  assert.equal(res.theorem, "SvmModel.Execution.cpi_no_signer_escalation");
});

test("checkCpiPrivilege rejects writable escalation and pubkey mismatch", () => {
  const writableEscalation = checkCpiPrivilege(
    { pubkey: 7, isSigner: true, isWritable: false },
    { pubkey: 7, isSigner: true, isWritable: true },
  );
  assert.equal(writableEscalation.ok, false);
  assert.equal(writableEscalation.code, "WRITABLE_ESCALATION");
  assert.equal(writableEscalation.theorem, "SvmModel.Execution.cpi_no_writable_escalation");

  const mismatch = checkCpiPrivilege(
    { pubkey: 7, isSigner: true, isWritable: true },
    { pubkey: 8, isSigner: false, isWritable: false },
  );
  assert.equal(mismatch.ok, false);
  assert.equal(mismatch.code, "PUBKEY_MISMATCH");
});

test("checkCpiPrivilege allows equal or attenuated privileges", () => {
  const preserved = checkCpiPrivilege(
    { pubkey: 7, isSigner: true, isWritable: true },
    { pubkey: 7, isSigner: true, isWritable: true },
  );
  assert.equal(preserved.ok, true);
  assert.deepEqual(preserved.granted, { pubkey: 7, isSigner: true, isWritable: true });

  const attenuated = checkCpiPrivilege(
    { pubkey: 7, isSigner: true, isWritable: true },
    { pubkey: 7, isSigner: false, isWritable: false },
  );
  assert.equal(attenuated.ok, true);
  assert.deepEqual(attenuated.granted, { pubkey: 7, isSigner: false, isWritable: false });
});

test("SVM_THEOREMS matches every public theorem in SvmModel/*.lean with >= 14 proven theorems", () => {
  const leanFiles = listLeanFiles(path.join(PKG_ROOT, "SvmModel"));
  assert.ok(leanFiles.length >= 2, "expected SvmModel/Account.lean and SvmModel/Execution.lean");

  const diskFqns = new Set();
  for (const file of leanFiles) {
    const src = fs.readFileSync(file, "utf8");
    const nsMatch = src.match(/^namespace\s+([A-Za-z0-9_.]+)/m);
    assert.ok(nsMatch, `missing namespace in ${file}`);
    const ns = nsMatch[1];
    for (const m of src.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)) {
      diskFqns.add(`${ns}.${m[1]}`);
    }
  }

  assert.ok(diskFqns.size >= 14, `expected >= 14 public theorems, found ${diskFqns.size}`);
  const exportedFqns = new Set(SVM_THEOREMS.map((t) => t.fqn));
  assert.deepEqual(exportedFqns, diskFqns);

  const requiredNames = [
    "rent_exempt_zero_bytes_exact",
    "rent_exempt_spl_mint_exact",
    "rent_exempt_monotonic",
    "transfer_conserves_lamports",
    "transfer_requires_owner",
    "transfer_requires_signer",
    "transfer_requires_writable",
    "transfer_rejects_overdraft",
    "non_owner_cannot_mutate_data",
    "readonly_account_immutable",
    "executable_account_immutable",
    "cpi_no_signer_escalation",
    "cpi_no_writable_escalation",
    "batch_conserves_total_lamports",
  ];
  const exportedNames = new Set(SVM_THEOREMS.map((t) => t.name));
  for (const name of requiredNames) {
    assert.ok(exportedNames.has(name), `missing required theorem: ${name}`);
  }
});

test("all Lean source files contain zero sorry and zero custom axiom declarations", () => {
  const leanFiles = listLeanFiles(PKG_ROOT);
  assert.ok(leanFiles.length >= 3, "expected root SvmModel.lean and module files");

  for (const file of leanFiles) {
    const src = fs.readFileSync(file, "utf8");
    const withoutComments = src
      .replace(/\/-[\s\S]*?-\//g, "")
      .replace(/--.*$/gm, "");
    assert.equal(
      /\bsorry\b/.test(withoutComments),
      false,
      `forbidden sorry found in ${path.relative(PKG_ROOT, file)}`,
    );
    assert.equal(
      /^\s*(?:private\s+|protected\s+)?axiom\b/m.test(withoutComments),
      false,
      `forbidden custom axiom found in ${path.relative(PKG_ROOT, file)}`,
    );
  }
});

test("lean-toolchain and lakefile.toml match package specification", () => {
  const toolchain = fs.readFileSync(path.join(PKG_ROOT, "lean-toolchain"), "utf8").trim();
  assert.equal(toolchain, LEAN_TOOLCHAIN);
  assert.equal(toolchain, "leanprover/lean4:v4.36.0");

  const lakefile = fs.readFileSync(path.join(PKG_ROOT, "lakefile.toml"), "utf8");
  assert.match(lakefile, /name\s*=\s*"svm-model"/);
  assert.match(lakefile, /\[\[lean_lib\]\][\s\S]*name\s*=\s*"SvmModel"/);
});

test("lake build succeeds with exit code 0 and zero compiler warnings", () => {
  const lakeBin = resolveLakeBinary();
  const proc = spawnSync(lakeBin, ["build"], {
    cwd: PKG_ROOT,
    env: leanEnv(),
    encoding: "utf8",
  });

  assert.equal(proc.error, undefined, `failed to spawn lake: ${proc.error?.message}`);
  assert.equal(
    proc.status,
    0,
    `lake build exited with ${proc.status}\nstdout:\n${proc.stdout}\nstderr:\n${proc.stderr}`,
  );
  const combined = `${proc.stdout ?? ""}\n${proc.stderr ?? ""}`;
  assert.equal(
    /\bwarning:/i.test(combined),
    false,
    `unexpected Lean compiler warning during lake build:\n${combined}`,
  );
});
