#!/usr/bin/env node
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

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

  const mutationsDir = path.join(PKG_ROOT, "mutations");
  const mutationFiles = fs
    .readdirSync(mutationsDir)
    .filter((f) => f.endsWith(".lean"))
    .sort();

  const mutationRows = [];
  let rejectedCount = 0;
  let allMutationsRejected = mutationFiles.length > 0;

  for (const file of mutationFiles) {
    const fullPath = path.join(mutationsDir, file);
    const start = Date.now();
    const proc = spawnSync(leanBin, [fullPath], {
      cwd: PKG_ROOT,
      encoding: "utf8",
      env,
    });
    const ms = Date.now() - start;
    const output = `${proc.stdout ?? ""}\n${proc.stderr ?? ""}`;
    const rejected = !proc.error && proc.status !== 0 && /error:/.test(output);

    if (rejected) {
      rejectedCount += 1;
    } else {
      allMutationsRejected = false;
    }

    mutationRows.push([
      file,
      proc.error ? "SPAWN_ERR" : String(proc.status),
      `${ms}ms`,
      rejected ? "REJECTED (OK)" : "ESCAPED (FAIL)",
      rejected ? firstErrorLine(output) : "Kernel exited 0 unexpectedly",
    ]);
  }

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

main();
