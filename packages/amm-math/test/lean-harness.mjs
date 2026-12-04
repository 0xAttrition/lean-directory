// Shared Lean harness for amm-math tests: one `lake env lean` invocation for
// positive controls and mutations, so a broken toolchain fails the control
// instead of passing as a "rejection".
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

export const PKG_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
export const ALLOWED_AXIOMS = new Set(["propext", "Quot.sound", "Classical.choice"]);
const HEADER_END = "-- END MUTATION HEADER\n";
const INFRA_FAILURE =
  /unknown module prefix|unknown package|could not resolve|failed to (?:download|fetch)|does not exist|no such file|elan|network|permission denied/i;

const elanBin = [process.env.ELAN_BIN, path.join(os.homedir(), ".elan", "bin")].find(
  (d) => d && fs.existsSync(d),
);
export const exe = (name) =>
  elanBin ? path.join(elanBin, name + (process.platform === "win32" ? ".exe" : "")) : name;
export const leanEnv = () => ({
  ...process.env,
  PATH: elanBin ? `${elanBin}${path.delimiter}${process.env.PATH ?? ""}` : process.env.PATH,
});

export function lakeBuild() {
  const r = spawnSync(exe("lake"), ["build"], { cwd: PKG_ROOT, env: leanEnv(), encoding: "utf8" });
  assert.equal(r.error, undefined, String(r.error));
  assert.equal(r.status, 0, r.stdout + r.stderr);
}

/** The single invocation used for controls and mutations; pass file "--stdin" with `input` for a batched script. */
export function runLean(file, input) {
  const r = spawnSync(exe("lake"), ["env", "lean", file], { cwd: PKG_ROOT, env: leanEnv(), encoding: "utf8", input });
  assert.equal(r.error, undefined, String(r.error));
  return { status: r.status, out: `${r.stdout ?? ""}\n${r.stderr ?? ""}` };
}

export function publicTheorems(relFile) {
  const src = fs.readFileSync(path.join(PKG_ROOT, relFile), "utf8");
  return [...src.matchAll(/^theorem\s+([A-Za-z0-9_]+)/gm)].map((m) => m[1]);
}

export function mutationText(m) {
  const production = fs.readFileSync(path.join(PKG_ROOT, m.module), "utf8").replace(/\r\n/g, "\n");
  assert.equal(production.split(m.original).length, 2, `${m.id}: original line must occur exactly once in ${m.module}`);
  const header = [
    `-- Deliberate exploit mutation: ${m.id}`,
    `-- Bug: ${m.bug}`,
    `-- Only difference from ${m.module}, one line:`,
    `--   was: ${m.original.trim()}`,
    `--   now: ${m.mutated.trim()}`,
    `-- Counterexample: ${m.counterexample}`,
    `-- Expected result: Lean 4 REJECTS \`${m.rejectedTheorem}\`.`,
  ].join("\n");
  return `${header}\n${HEADER_END}${production.replace(m.original, m.mutated)}`;
}

function declarationRange(lines, theorem) {
  const start = lines.findIndex((l) => new RegExp(`^theorem ${theorem}\\b`).test(l));
  assert.ok(start >= 0, `theorem ${theorem} not found`);
  let end = lines.length;
  for (let i = start + 1; i < lines.length; i++) {
    if (/^(?:private |protected )?(?:theorem|lemma|def|abbrev|structure|namespace|end |\/-)/.test(lines[i])) {
      end = i;
      break;
    }
  }
  return [start + 1, end]; // 1-based inclusive line numbers
}

/**
 * Positive control, then mutation, with the same invocation:
 * 1. the mutation file is the production module plus a header and one changed line;
 * 2. the reverted text (the production module) compiles with zero errors;
 * 3. the mutation fails, with an error inside the intended theorem, every error
 *    inside the module body, and no infrastructure or import failure.
 */
export function checkMutation(m) {
  const file = path.join(PKG_ROOT, m.file);
  const text = fs.readFileSync(file, "utf8").replace(/\r\n/g, "\n");
  assert.equal(text, mutationText(m), `${m.file} is out of sync with ${m.module}; regenerate it`);

  const reverted = text.slice(text.indexOf(HEADER_END) + HEADER_END.length).replace(m.mutated, m.original);
  assert.equal(reverted, fs.readFileSync(path.join(PKG_ROOT, m.module), "utf8").replace(/\r\n/g, "\n"));
  const controlDir = fs.mkdtempSync(path.join(os.tmpdir(), "amm-control-"));
  const control = path.join(controlDir, path.basename(m.module));
  fs.writeFileSync(control, reverted);
  const c = runLean(control);
  assert.equal(c.status, 0, `positive control for ${m.id} failed:\n${c.out}`);
  assert.doesNotMatch(c.out, /error:/);

  const r = runLean(file);
  assert.notEqual(r.status, 0, `lean accepted ${m.file}`);
  assert.doesNotMatch(r.out, INFRA_FAILURE, `infrastructure failure, not a rejection:\n${r.out}`);
  const errorLines = [...r.out.matchAll(/:(\d+):\d+: error/g)].map((x) => Number(x[1]));
  assert.ok(errorLines.length > 0, r.out);
  const lines = text.split("\n");
  const headerLines = text.slice(0, text.indexOf(HEADER_END)).split("\n").length;
  for (const l of errorLines) assert.ok(l > headerLines, `error at line ${l} is outside the module body`);
  const [lo, hi] = declarationRange(lines, m.rejectedTheorem);
  assert.ok(
    errorLines.some((l) => l >= lo && l <= hi),
    `no error inside ${m.rejectedTheorem} (lines ${lo}-${hi}); errors at ${errorLines.join(", ")}`,
  );
}

export function axiomAudit(rootModule, fqns) {
  const script = path.join(fs.mkdtempSync(path.join(os.tmpdir(), "amm-ax-")), "Axioms.lean");
  fs.writeFileSync(script, [`import ${rootModule}`, ...fqns.map((n) => `#print axioms ${n}`)].join("\n"));
  const r = runLean(script);
  assert.equal(r.status, 0, r.out);
  const out = r.out.replace(/\s+/g, " ");
  const blocks = [...out.matchAll(/'([A-Za-z0-9_.]+)' (?:depends on axioms: \[([^\]]*)\]|does not depend on any axioms)/g)];
  assert.deepEqual(blocks.map((b) => b[1]).sort(), [...fqns].sort(), out);
  for (const [, name, axioms = ""] of blocks) {
    for (const ax of axioms.split(",").map((s) => s.trim()).filter(Boolean)) {
      assert.ok(ALLOWED_AXIOMS.has(ax), `${name} uses ${ax}`);
    }
  }
}

/** Minimal JSON Schema check for the keywords registry/tool.schema.json uses. */
export function validateSchema(value, schema, at = "$") {
  const errors = [];
  const t = schema.type;
  const typeOk =
    t === undefined ||
    (t === "object" && value !== null && typeof value === "object" && !Array.isArray(value)) ||
    (t === "array" && Array.isArray(value)) ||
    (t === "string" && typeof value === "string") ||
    (t === "boolean" && typeof value === "boolean");
  if (!typeOk) return [`${at}: expected ${t}`];
  if (schema.enum && !schema.enum.includes(value)) errors.push(`${at}: not in enum`);
  if (typeof value === "string") {
    if (schema.minLength !== undefined && value.length < schema.minLength) errors.push(`${at}: shorter than ${schema.minLength}`);
    if (schema.maxLength !== undefined && value.length > schema.maxLength) errors.push(`${at}: longer than ${schema.maxLength} (${value.length})`);
    if (schema.pattern && !new RegExp(schema.pattern, "u").test(value)) errors.push(`${at}: does not match ${schema.pattern}`);
    if (schema.format === "uri" && !URL.canParse(value)) errors.push(`${at}: not a URI`);
  }
  for (const key of schema.required ?? []) if (!(key in value)) errors.push(`${at}: missing ${key}`);
  for (const [k, sub] of Object.entries(schema.properties ?? {})) {
    if (value && typeof value === "object" && k in value) errors.push(...validateSchema(value[k], sub, `${at}.${k}`));
  }
  if (schema.items && Array.isArray(value)) value.forEach((v, i) => errors.push(...validateSchema(v, schema.items, `${at}[${i}]`)));
  const known = new Set(["$schema", "$id", "title", "description", "type", "required", "properties", "enum",
    "minLength", "maxLength", "pattern", "format", "items"]);
  for (const k of Object.keys(schema)) assert.ok(known.has(k), `schema keyword ${k} is not checked by this validator`);
  return errors;
}
