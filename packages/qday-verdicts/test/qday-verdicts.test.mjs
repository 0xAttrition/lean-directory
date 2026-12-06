import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

const ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const read = (p) => fs.readFileSync(path.join(ROOT, p), "utf8");
const strip = (s) => s.replace(/\/-[\s\S]*?-\//g, "").replace(/--.*$/gm, "");
const leanFiles = ["QdayVerdicts.lean", "QdayVerdicts/Rules.lean", "QdayVerdicts/Theorems.lean"];

test("every theorem named in the README exists in the Lean source", () => {
  const src = strip(read("QdayVerdicts/Theorems.lean"));
  const names = [...read("README.md").matchAll(/^\| `([A-Za-z0-9_']+)` \|/gm)].map((m) => m[1]);
  assert.equal(names.length, 9);
  for (const n of [...names, "firstAttackable_some", "firstAttackable_none"]) {
    assert.match(src, new RegExp(`^\\s*(theorem|lemma)\\s+${n}\\b`, "m"), n);
  }
});

test("no sorry, axiom, native_decide or Qday namespace leftovers", () => {
  for (const f of leanFiles) {
    const s = strip(read(f));
    assert.doesNotMatch(s, /\bsorry\b|\bnative_decide\b|^\s*axiom\b|\bQday\./m, f);
  }
});

test("toolchain, lakefile and root module agree", () => {
  assert.equal(read("lean-toolchain").trim(), "leanprover/lean4:v4.36.0");
  assert.match(read("lakefile.toml"), /name = "QdayVerdicts"/);
  assert.match(read("QdayVerdicts.lean"), /import QdayVerdicts\.Rules[\s\S]*import QdayVerdicts\.Theorems/);
  assert.match(read("QdayVerdicts/Theorems.lean"), /namespace QdayVerdicts/);
});
