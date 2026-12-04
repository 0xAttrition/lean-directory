#!/usr/bin/env node
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { VAULT_MUTATIONS } from "../src/index.mjs";

const __dirname = path.dirname(fileURLToPath(import.meta.url));
const PKG_ROOT = path.resolve(__dirname, "..");
// Same rule as the amm-math and share-math harnesses: a broken toolchain is not a rejection.
const INFRA_FAILURE =
  /unknown module prefix|unknown package|could not resolve|failed to (?:download|fetch)|does not exist|no such file|elan|network|permission denied/i;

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

function buildEnv() {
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

function pad(text, width) {
  const str = String(text);
  return str.length >= width ? str : str + " ".repeat(width - str.length);
}

function printTable(title, headers, rows) {
  const widths = headers.map((h, i) =>
    Math.max(h.length, ...rows.map((r) => String(r[i]).length))
  );
  const border = `+${widths.map((w) => "-".repeat(w + 2)).join("+")}+`;
  const formatRow = (cols) =>
    `| ${cols.map((c, i) => pad(c, widths[i])).join(" | ")} |`;

  console.log(`\n${title}`);
  console.log(border);
  console.log(formatRow(headers));
  console.log(border);
  for (const row of rows) {
    console.log(formatRow(row));
  }
  console.log(border);
}

function firstErrorLine(output) {
  const lines = output.split(/\r?\n/).map((l) => l.trim()).filter(Boolean);
  const errLine = lines.find((l) => l.includes("error:"));
  if (!errLine) {
    return "(no error line)";
  }
  const idx = errLine.indexOf("error:");
  const summary = errLine.slice(idx);
  return summary.length > 56 ? `${summary.slice(0, 53)}...` : summary;
}

function main() {
  const env = buildEnv();
  const lakeBin = resolveBinary("lake", process.env.LAKE_BIN);
  const leanBin = resolveBinary("lean", process.env.LEAN_BIN);

  const specsDir = path.join(PKG_ROOT, "VaultSpecs");
  const specFiles = fs
    .readdirSync(specsDir)
    .filter((f) => f.endsWith(".lean"))
    .sort();

  const specAudit = [];
  let totalTheorems = 0;
  let auditFailed = false;

  for (const file of specFiles) {
    const fullPath = path.join(specsDir, file);
    const src = fs.readFileSync(fullPath, "utf8");
    const hasSorry = /\bsorry\b/.test(src);
    const hasAxiom = /^\s*axiom\b/m.test(src);
    const theorems = src.match(/^theorem\s+\w+/gm) ?? [];
    totalTheorems += theorems.length;
    if (hasSorry || hasAxiom) {
      auditFailed = true;
    }
    specAudit.push({
      module: `VaultSpecs.${file.replace(/\.lean$/, "")}`,
      theorems: theorems.length,
      hasSorry,
      hasAxiom,
    });
  }

  const buildStart = Date.now();
  const buildProc = spawnSync(lakeBin, ["build"], {
    cwd: PKG_ROOT,
    encoding: "utf8",
    env,
  });
  const buildMs = Date.now() - buildStart;
  const buildOk = !buildProc.error && buildProc.status === 0 && !auditFailed;

  const specRows = specAudit.map((s) => [
    s.module,
    String(s.theorems),
    s.hasSorry ? "YES (FAIL)" : "0",
    s.hasAxiom ? "YES (FAIL)" : "0",
    buildOk && !s.hasSorry && !s.hasAxiom ? "PASS" : "FAIL",
  ]);

  printTable(
    `Production Specs (lake build: ${buildOk ? "OK" : "FAILED"} in ${buildMs}ms)`,
    ["Module", "Theorems", "Sorry", "Axiom", "Status"],
    specRows
  );

  if (!buildOk) {
    if (buildProc.error) {
      console.error(`Failed to execute ${lakeBin}: ${buildProc.error.message}`);
    }
    const buildOutput = `${buildProc.stdout ?? ""}\n${buildProc.stderr ?? ""}`.trim();
    if (buildOutput) {
      console.error(buildOutput);
    }
  }

  // Each mutation file is its production module with one line changed (the amm-math and share-math
  // standard). `--write` regenerates the files from VaultSpecs/*.lean and VAULT_MUTATIONS.
  const mutationsDir = path.join(PKG_ROOT, "mutations");
  const mutationFiles = fs
    .readdirSync(mutationsDir)
    .filter((f) => f.endsWith(".lean"))
    .sort();
  if (process.argv.includes("--write")) {
    for (const m of VAULT_MUTATIONS) fs.writeFileSync(path.join(PKG_ROOT, m.mutationFile), mutationText(m));
  }

  const mutationRows = [];
  let rejectedCount = 0;
  let allMutationsRejected =
    mutationFiles.length > 0 && mutationFiles.length === VAULT_MUTATIONS.length;
  const runLean = (file) => {
    const proc = spawnSync(leanBin, [file], { cwd: PKG_ROOT, encoding: "utf8", env });
    return { proc, output: `${proc.stdout ?? ""}\n${proc.stderr ?? ""}` };
  };
  const controlDir = fs.mkdtempSync(path.join(os.tmpdir(), "vault-specs-control-"));

  for (const file of mutationFiles) {
    const start = Date.now();
    const meta = VAULT_MUTATIONS.find((m) => m.mutationFile === `mutations/${file}`);
    let failure = meta ? null : "not listed in VAULT_MUTATIONS";
    let result = null;

    if (!failure) {
      try {
        failure = checkMutation(meta, file);
      } catch (err) {
        failure = err.message;
      }
    }

    function checkMutation(m, name) {
      const text = fs.readFileSync(path.join(mutationsDir, name), "utf8").replace(/\r\n/g, "\n");
      if (text !== mutationText(m)) return "out of sync with its production module; run with --write";
      const production = readModule(m);

      // 1. Positive control first: the reverted text is the production module and must compile cleanly.
      const control = path.join(controlDir, name);
      fs.writeFileSync(control, production);
      const c = runLean(control);
      if (c.proc.error || c.proc.status !== 0 || /error:/.test(c.output)) {
        return `reverted control does not compile: ${firstErrorLine(c.output)}`;
      }

      // 2. The mutation fails, every error sits inside a theorem the mutation names, and at least
      //    one sits inside brokenTheorem. A toolchain or import failure is not a rejection.
      result = runLean(path.join(mutationsDir, name));
      if (result.proc.error) return `spawn failed: ${result.proc.error.message}`;
      if (result.proc.status === 0) return "Kernel exited 0 unexpectedly";
      if (INFRA_FAILURE.test(result.output)) return "toolchain or import failure, not a rejection";
      const errorLines = [...result.output.matchAll(/:(\d+):\d+: error/g)].map((x) => Number(x[1]));
      if (errorLines.length === 0) return "no located error";
      const lines = text.split("\n");
      const named = m.affectedTheorems.map((t) => [t, declarationRange(lines, t.split(".").pop())]);
      const inside = ([lo, hi]) => (l) => l >= lo && l <= hi;
      const stray = errorLines.filter((l) => !named.some(([, r]) => inside(r)(l)));
      if (stray.length) return `error outside the named theorems at line(s) ${stray.join(", ")}`;
      const broken = declarationRange(lines, m.brokenTheorem.split(".").pop());
      if (!errorLines.some(inside(broken))) return `no error inside ${m.brokenTheorem}`;
      // affectedTheorems is published as the set the kernel rejects: no over-claim either.
      const unbroken = named.filter(([, r]) => !errorLines.some(inside(r))).map(([t]) => t);
      if (unbroken.length) return `named but not rejected: ${unbroken.join(", ")}`;
      return null;
    }

    const ms = Date.now() - start;
    const rejected = failure === null;
    if (rejected) {
      rejectedCount += 1;
    } else {
      allMutationsRejected = false;
    }

    mutationRows.push([
      file,
      result ? String(result.proc.status) : "-",
      `${ms}ms`,
      rejected ? "REJECTED (OK)" : "ESCAPED (FAIL)",
      rejected ? firstErrorLine(result.output) : failure,
    ]);
  }
  fs.rmSync(controlDir, { recursive: true, force: true });

  printTable(
    `Exploit Mutations (${rejectedCount}/${mutationFiles.length} rejected by Lean 4 kernel)`,
    ["Mutation File", "Exit", "Time", "Status", "Kernel Diagnostic"],
    mutationRows
  );

  const ok = buildOk && allMutationsRejected;
  const sorryCount = specAudit.filter((s) => s.hasSorry).length;
  const axiomCount = specAudit.filter((s) => s.hasAxiom).length;
  console.log(
    `\nSummary: ${specAudit.length} specs (${totalTheorems} theorems, ${sorryCount} sorry, ${axiomCount} custom axioms) | ${rejectedCount}/${mutationFiles.length} exploits rejected | ${ok ? "ALL CHECKS PASSED" : "FAILED"}`
  );

  process.exit(ok ? 0 : 1);
}

const HEADER_END = "-- END MUTATION HEADER\n";

/** VaultSpecs.FeeSplitter.x -> VaultSpecs/FeeSplitter.lean, LF line endings. */
function moduleFile(m) {
  return path.join(PKG_ROOT, ...m.brokenTheorem.split(".").slice(0, -1)) + ".lean";
}
function readModule(m) {
  return fs.readFileSync(moduleFile(m), "utf8").replace(/\r\n/g, "\n");
}

/** Production module with safeLine swapped for buggyLine, under a comment header. */
export function mutationText(m) {
  const production = readModule(m);
  const lines = production.split("\n");
  const at = lines.flatMap((l, i) => (l === m.safeLine ? [i] : []));
  if (at.length !== 1) throw new Error(`${m.id}: safe line must occur exactly once in ${path.basename(moduleFile(m))}`);
  lines[at[0]] = m.buggyLine;
  const header = [
    `-- Deliberate exploit mutation: ${m.id}`,
    `-- Bug: ${m.plainEnglish}`,
    `-- Only difference from VaultSpecs/${path.basename(moduleFile(m))}, one line:`,
    `--   was: ${m.safeLine.trim()}`,
    `--   now: ${m.buggyLine.trim()}`,
    `-- Expected result: Lean 4 REJECTS \`${m.brokenTheorem}\`.`,
  ].join("\n");
  return `${header}\n${HEADER_END}${lines.join("\n")}`;
}

function declarationRange(lines, theorem) {
  const start = lines.findIndex((l) => new RegExp(`^theorem ${theorem}\\b`).test(l));
  if (start < 0) throw new Error(`theorem ${theorem} not found`);
  let end = lines.length;
  for (let i = start + 1; i < lines.length; i++) {
    if (/^(?:private |protected )?(?:theorem|lemma|def|abbrev|structure|namespace|end |\/-)/.test(lines[i])) {
      end = i;
      break;
    }
  }
  return [start + 1, end]; // 1-based inclusive line numbers
}

main();
