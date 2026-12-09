import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import {
  LEAN_TOOLCHAIN,
  THEOREM_COUNT,
  VAULT_SPECS,
  VAULT_MUTATIONS,
  evaluateVaultConfig,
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

function resolveBinary(name, envOverride) {
  const ext = process.platform === "win32" ? ".exe" : "";
  const elanDir = resolveElanBinDir();
  const candidates = [
    envOverride,
    elanDir ? path.join(elanDir, `${name}${ext}`) : null,
    name,
  ].filter(Boolean);

  for (const candidate of candidates) {
    if (candidate === name || fs.existsSync(candidate)) {
      return candidate;
    }
  }
  return name;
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

/**
 * Parse every public `theorem <name>` declaration in `VaultSpecs/*.lean`
 * into its fully qualified `<namespace>.<name>` identifier.
 */
function collectLeanTheoremFqns() {
  const specsDir = path.join(PKG_ROOT, "VaultSpecs");
  const files = fs
    .readdirSync(specsDir)
    .filter((f) => f.endsWith(".lean"))
    .sort();

  const fqns = new Set();
  for (const file of files) {
    const src = fs.readFileSync(path.join(specsDir, file), "utf8");
    const nsMatch = src.match(/^namespace\s+([A-Za-z0-9_.]+)/m);
    assert.ok(nsMatch, `Missing namespace declaration in VaultSpecs/${file}`);
    const ns = nsMatch[1];

    const matches = src.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm);
    for (const m of matches) {
      fqns.add(`${ns}.${m[1]}`);
    }
  }
  return fqns;
}

/**
 * Parse every `// @lean-theorem <FQN>` annotation across all `anchor/*.rs` files.
 */
function collectAnchorAnnotations() {
  const anchorDir = path.join(PKG_ROOT, "anchor");
  const files = fs
    .readdirSync(anchorDir)
    .filter((f) => f.endsWith(".rs"))
    .sort();

  const entries = [];
  for (const file of files) {
    const src = fs.readFileSync(path.join(anchorDir, file), "utf8");
    const lines = src.split(/\r?\n/);
    const fileAnnotations = [];
    lines.forEach((line, idx) => {
      const m = line.match(/\/\/\s*@lean-theorem\s+([A-Za-z0-9_.]+)/);
      if (m) {
        fileAnnotations.push({ file: `anchor/${file}`, line: idx + 1, fqn: m[1] });
      }
    });
    entries.push({ file: `anchor/${file}`, annotations: fileAnnotations });
  }
  return entries;
}

function runLeanOnMutation(file) {
  const leanBin = resolveBinary("lean", process.env.LEAN_BIN);
  const fullPath = path.join(PKG_ROOT, "mutations", file);
  const proc = spawnSync(leanBin, [fullPath], {
    cwd: PKG_ROOT,
    encoding: "utf8",
    env: leanEnv(),
  });
  assert.equal(proc.error, undefined, `Failed to spawn Lean binary ${leanBin}`);
  assert.notEqual(
    proc.status,
    0,
    `Expected Lean 4 kernel to REJECT exploit ${file}, but it exited 0`
  );
  const combinedOutput = `${proc.stdout ?? ""}\n${proc.stderr ?? ""}`;
  assert.match(
    combinedOutput,
    /error:/,
    `Expected Lean 4 error output for ${file}, got:\n${combinedOutput}`
  );
  return combinedOutput;
}

test("VAULT_SPECS matches all 5 Lean modules and 31 real theorem declarations", () => {
  assert.equal(LEAN_TOOLCHAIN, "leanprover/lean4:v4.36.0");
  assert.deepEqual(
    VAULT_SPECS.map((s) => s.contract),
    ["TokenVault", "FeeSplitter", "Escrow", "TimeLockVault", "TokenVaultTraces"]
  );
  assert.equal(THEOREM_COUNT, 31);

  let sourceTheoremTotal = 0;
  for (const spec of VAULT_SPECS) {
    const leanPath = path.join(PKG_ROOT, spec.leanFile);
    const anchorPath = path.join(PKG_ROOT, spec.anchorFile);
    assert.ok(fs.existsSync(leanPath), `Missing Lean file: ${leanPath}`);
    assert.ok(fs.existsSync(anchorPath), `Missing Anchor file: ${anchorPath}`);

    const leanSrc = fs.readFileSync(leanPath, "utf8");
    const publicTheorems = leanSrc.match(/^theorem\s+\w+/gm) ?? [];
    assert.equal(
      publicTheorems.length,
      spec.theorems.length,
      `Theorem count mismatch in ${spec.leanFile}`
    );
    sourceTheoremTotal += publicTheorems.length;

    for (const thm of spec.theorems) {
      assert.ok(
        leanSrc.includes(`theorem ${thm.name}`),
        `Missing theorem ${thm.name} in ${spec.leanFile}`
      );
      assert.equal(thm.qualifiedName, `${spec.leanModule}.${thm.name}`);
    }
  }

  assert.equal(sourceTheoremTotal, THEOREM_COUNT);
});

test("VaultSpecs.lean root library imports every module in VaultSpecs/", () => {
  const rootSrc = fs.readFileSync(path.join(PKG_ROOT, "VaultSpecs.lean"), "utf8");
  const moduleFiles = fs
    .readdirSync(path.join(PKG_ROOT, "VaultSpecs"))
    .filter((f) => f.endsWith(".lean"))
    .sort();

  assert.equal(moduleFiles.length, 5);
  for (const file of moduleFiles) {
    const modName = `VaultSpecs.${file.replace(/\.lean$/, "")}`;
    assert.match(
      rootSrc,
      new RegExp(`^import\\s+${modName.replace(".", "\\.")}\\s*$`, "m"),
      `VaultSpecs.lean must import ${modName}`
    );
  }
});

test("Zero sorry and zero custom axiom across all production Lean files", () => {
  const prodFiles = [
    path.join(PKG_ROOT, "VaultSpecs.lean"),
    ...fs
      .readdirSync(path.join(PKG_ROOT, "VaultSpecs"))
      .filter((f) => f.endsWith(".lean"))
      .map((f) => path.join(PKG_ROOT, "VaultSpecs", f)),
  ];

  assert.equal(prodFiles.length, 6);
  for (const fullPath of prodFiles) {
    const src = fs.readFileSync(fullPath, "utf8");
    const rel = path.relative(PKG_ROOT, fullPath);
    assert.equal(/\bsorry\b/.test(src), false, `Found sorry in ${rel}`);
    assert.equal(/^\s*axiom\b/m.test(src), false, `Found custom axiom in ${rel}`);
    assert.equal(/\badmit\b/.test(src), false, `Found admit in ${rel}`);
  }
});

test("Cross-reference audit: every // @lean-theorem in all 4 anchor/*.rs files resolves to a real Lean theorem", () => {
  const leanFqns = collectLeanTheoremFqns();
  const anchorEntries = collectAnchorAnnotations();

  assert.deepEqual(
    anchorEntries.map((e) => e.file),
    [
      "anchor/escrow.rs",
      "anchor/fee_splitter.rs",
      "anchor/timelock_vault.rs",
      "anchor/token_vault.rs",
    ]
  );

  let totalAnnotations = 0;
  for (const entry of anchorEntries) {
    assert.ok(
      entry.annotations.length >= 5,
      `${entry.file} should have at least 5 // @lean-theorem annotations, found ${entry.annotations.length}`
    );
    for (const ann of entry.annotations) {
      totalAnnotations += 1;
      assert.ok(
        leanFqns.has(ann.fqn),
        `Dangling annotation in ${ann.file}:${ann.line}: ${ann.fqn} does not match any theorem in VaultSpecs/*.lean`
      );
    }
  }
  assert.ok(totalAnnotations >= THEOREM_COUNT);
});

test("Cross-reference coverage: every Lean theorem in VaultSpecs/*.lean is annotated in anchor/*.rs", () => {
  const leanFqns = collectLeanTheoremFqns();
  const anchorEntries = collectAnchorAnnotations();
  const referenced = new Set();
  for (const entry of anchorEntries) {
    for (const ann of entry.annotations) {
      referenced.add(ann.fqn);
    }
  }

  for (const fqn of leanFqns) {
    assert.ok(
      referenced.has(fqn),
      `Lean theorem ${fqn} is missing a // @lean-theorem annotation in anchor/*.rs`
    );
  }
});

test("VAULT_MUTATIONS exposes all 8 exploits with complete metadata and valid theorem targets", () => {
  assert.deepEqual(
    VAULT_MUTATIONS.map((m) => m.id),
    [
      "skip_signer_check",
      "bps_exceeds_10000",
      "leak_rounding_dust",
      "escrow_double_claim",
      "early_cliff_drain",
      "fee_splitter_zero_share",
      "escrow_short_payment",
      "timelock_vest_from_zero",
    ]
  );

  const leanFqns = collectLeanTheoremFqns();
  const requiredFields = [
    "id",
    "contract",
    "label",
    "plainEnglish",
    "buggyLine",
    "safeLine",
    "brokenTheorem",
    "kernelError",
    "anchorImpact",
    "mutationFile",
  ];

  for (const mutation of VAULT_MUTATIONS) {
    for (const field of requiredFields) {
      assert.equal(
        typeof mutation[field],
        "string",
        `Mutation ${mutation.id} missing string field ${field}`
      );
      assert.ok(
        mutation[field].length > 0,
        `Mutation ${mutation.id} has empty field ${field}`
      );
    }
    assert.notEqual(mutation.buggyLine, mutation.safeLine);
    assert.ok(
      leanFqns.has(mutation.brokenTheorem),
      `Mutation ${mutation.id} brokenTheorem ${mutation.brokenTheorem} not found in VaultSpecs/*.lean`
    );
    for (const thm of mutation.affectedTheorems) {
      assert.ok(
        leanFqns.has(thm),
        `Mutation ${mutation.id} affectedTheorem ${thm} not found in VaultSpecs/*.lean`
      );
    }
    assert.ok(
      fs.existsSync(path.join(PKG_ROOT, mutation.mutationFile)),
      `Missing mutation file ${mutation.mutationFile}`
    );
  }
});

test("evaluateVaultConfig passes cleanly on undefined, [], {}, and all-false toggles", () => {
  const allFalse = Object.fromEntries(VAULT_MUTATIONS.map((m) => [m.id, false]));
  for (const input of [undefined, [], {}, allFalse]) {
    const res = evaluateVaultConfig(input);
    assert.equal(res.verified, true);
    assert.deepEqual(res.activeBugs, []);
    assert.deepEqual(res.unknownMutationIds, []);
    assert.equal(res.theoremCount, THEOREM_COUNT);
    assert.equal(res.passedCount, THEOREM_COUNT);
    assert.deepEqual(res.failedTheorems, []);
    assert.ok(!res.leanSource.includes("BUG ["));
    assert.ok(res.kernelOutput.includes("0 sorry"));
    assert.ok(res.kernelOutput.includes("VaultSpecs.TimeLockVault"));
    assert.ok(res.kernelOutput.includes("VaultSpecs.Traces"));
    for (const mutation of VAULT_MUTATIONS) {
      assert.ok(
        res.leanSource.includes(mutation.safeLine),
        `Clean leanSource should include safe line for ${mutation.id}`
      );
    }
  }
});

for (const mutation of VAULT_MUTATIONS) {
  test(`evaluateVaultConfig catches single mutation: ${mutation.id}`, () => {
    const res = evaluateVaultConfig([mutation.id]);
    assert.equal(res.verified, false, `${mutation.id} must fail verification`);
    assert.equal(res.activeBugs.length, 1);
    assert.equal(res.activeBugs[0].id, mutation.id);
    assert.deepEqual(res.unknownMutationIds, []);
    assert.ok(
      res.failedTheorems.includes(mutation.brokenTheorem),
      `${mutation.id} should report broken theorem ${mutation.brokenTheorem}`
    );
    assert.equal(res.passedCount, res.theoremCount - res.failedTheorems.length);
    assert.ok(res.passedCount < res.theoremCount);
    assert.ok(
      res.leanSource.includes(mutation.buggyLine),
      `${mutation.id} leanSource should contain buggyLine`
    );
    assert.ok(
      res.kernelOutput.includes(mutation.brokenTheorem),
      `${mutation.id} kernelOutput should mention brokenTheorem`
    );
  });
}

test("evaluateVaultConfig deduplicates overlapping failedTheorems on combined FeeSplitter mutations", () => {
  const combined = evaluateVaultConfig([
    "bps_exceeds_10000",
    "leak_rounding_dust",
    "fee_splitter_zero_share",
    "bps_exceeds_10000",
  ]);
  assert.equal(combined.verified, false);
  assert.deepEqual(
    combined.activeBugs.map((b) => b.id),
    ["bps_exceeds_10000", "leak_rounding_dust", "fee_splitter_zero_share"]
  );
  assert.equal(new Set(combined.failedTheorems).size, combined.failedTheorems.length);
  assert.equal(combined.failedTheorems.length, 4);
  assert.equal(combined.passedCount, THEOREM_COUNT - 4);
});

test("evaluateVaultConfig activates all 8 mutations simultaneously via boolean toggle map", () => {
  const toggles = Object.fromEntries(VAULT_MUTATIONS.map((m) => [m.id, true]));
  const res = evaluateVaultConfig(toggles);
  assert.equal(res.verified, false);
  assert.equal(res.activeBugs.length, 8);
  assert.deepEqual(res.unknownMutationIds, []);
  // 1 (TokenVault) + 4 (FeeSplitter) + 2 (Escrow) + 4 (TimeLockVault) = 11 unique theorems the kernel rejects
  // (measured by bin/verify-mutations.mjs, which fails if affectedTheorems over- or under-claims)
  assert.equal(res.failedTheorems.length, 11);
  assert.equal(res.passedCount, THEOREM_COUNT - 11);
  for (const m of VAULT_MUTATIONS) {
    // Two settle-guard mutations merge into one line, so check each bug's marker rather than its exact line.
    assert.ok(
      res.leanSource.includes(`BUG [${m.id}]`),
      `Combined leanSource missing BUG marker for ${m.id}`
    );
    assert.ok(res.kernelOutput.includes(m.id));
  }
});

test("evaluateVaultConfig rejects unknown mutation IDs in arrays, toggle maps, and non-string entries", () => {
  const fromArray = evaluateVaultConfig([
    "unknown_bug_id",
    "",
    "unknown_bug_id",
    null,
    42,
    "early_cliff_drain",
  ]);
  assert.equal(fromArray.verified, false);
  assert.deepEqual(
    fromArray.activeBugs.map((b) => b.id),
    ["early_cliff_drain"]
  );
  assert.deepEqual(fromArray.unknownMutationIds, ["unknown_bug_id", ""]);

  const unknownOnly = evaluateVaultConfig(["nonexistent_exploit"]);
  assert.equal(unknownOnly.verified, true);
  assert.deepEqual(unknownOnly.activeBugs, []);
  assert.deepEqual(unknownOnly.unknownMutationIds, ["nonexistent_exploit"]);

  const fromObject = evaluateVaultConfig({
    bogus_toggle: true,
    ignored_false: false,
    skip_signer_check: true,
  });
  assert.deepEqual(
    fromObject.activeBugs.map((b) => b.id),
    ["skip_signer_check"]
  );
  assert.deepEqual(fromObject.unknownMutationIds, ["bogus_toggle"]);
});

test("Real Lean 4 kernel rejects all 4 original exploit mutations in mutations/", () => {
  const originals = [
    "bps_exceeds_10000.lean",
    "escrow_double_claim.lean",
    "leak_rounding_dust.lean",
    "skip_signer_check.lean",
  ];
  for (const file of originals) {
    runLeanOnMutation(file);
  }
});

test("Real Lean 4 kernel rejects the cliff, zero-share, short-payment and vest-from-zero mutations", () => {
  const mutationsDir = path.join(PKG_ROOT, "mutations");
  const allMutationFiles = fs
    .readdirSync(mutationsDir)
    .filter((f) => f.endsWith(".lean"))
    .sort();

  assert.deepEqual(allMutationFiles, [
    "bps_exceeds_10000.lean",
    "early_cliff_drain.lean",
    "escrow_double_claim.lean",
    "escrow_short_payment.lean",
    "fee_splitter_zero_share.lean",
    "leak_rounding_dust.lean",
    "skip_signer_check.lean",
    "timelock_vest_from_zero.lean",
  ]);

  const cliffOut = runLeanOnMutation("early_cliff_drain.lean");
  assert.match(cliffOut, /unsolved goals/);

  const zeroShareOut = runLeanOnMutation("fee_splitter_zero_share.lean");
  assert.match(zeroShareOut, /omega could not prove the goal/);

  assert.match(runLeanOnMutation("escrow_short_payment.lean"), /e\.takerDeposit \+ payment = e\.takerAmount/);
  assert.match(runLeanOnMutation("timelock_vest_from_zero.lean"), /v\.totalAllocation \* currentSlot \/ v\.endSlot/);
});

test("bin/verify-mutations.mjs CLI runs lake build and verifies all 8 mutations with exit 0", () => {
  const cliPath = path.join(PKG_ROOT, "bin", "verify-mutations.mjs");
  const proc = spawnSync(process.execPath, [cliPath], {
    cwd: PKG_ROOT,
    encoding: "utf8",
    env: leanEnv(),
  });

  assert.equal(proc.error, undefined);
  assert.equal(
    proc.status,
    0,
    `verify-mutations.mjs exited ${proc.status}:\n${proc.stdout}\n${proc.stderr}`
  );
  assert.match(proc.stdout, /Production Specs \(lake build: OK/);
  assert.match(proc.stdout, /Exploit Mutations \(8\/8 rejected by Lean 4 kernel\)/);
  assert.match(proc.stdout, /31 theorems, 0 sorry, 0 custom axioms/);
  assert.match(proc.stdout, /ALL CHECKS PASSED/);
});

test("Real lake build compiles VaultSpecs with exit 0 and zero warnings", () => {
  const lakeBin = resolveBinary("lake", process.env.LAKE_BIN);
  const proc = spawnSync(lakeBin, ["build"], {
    cwd: PKG_ROOT,
    encoding: "utf8",
    env: leanEnv(),
  });

  assert.equal(proc.error, undefined);
  assert.equal(proc.status, 0, `lake build failed:\n${proc.stdout}\n${proc.stderr}`);
  const combined = `${proc.stdout ?? ""}\n${proc.stderr ?? ""}`;
  assert.equal(/\bwarning:/i.test(combined), false, `Unexpected Lean warnings:\n${combined}`);
});
