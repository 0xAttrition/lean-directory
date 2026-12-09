import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";

import * as SM from "../src/index.mjs";

const PKG_ROOT = path.resolve(path.dirname(fileURLToPath(import.meta.url)), "..");
const REPO_ROOT = path.resolve(PKG_ROOT, "..", "..");
const EXT = process.platform === "win32" ? ".exe" : "";
const ELAN_BIN = process.env.ELAN_BIN ?? path.join(os.homedir(), ".elan", "bin");
const bin = (name) => {
  const p = path.join(ELAN_BIN, name + EXT);
  return fs.existsSync(p) ? p : name;
};
const run = (cmd, args, opts = {}) => spawnSync(cmd, args, { cwd: PKG_ROOT, encoding: "utf8", ...opts });

const LEAN_FILES = fs.readdirSync(path.join(PKG_ROOT, "ShareMath")).filter((f) => f.endsWith(".lean")).sort();
const readLean = (f) => fs.readFileSync(path.join(PKG_ROOT, "ShareMath", f), "utf8");
const PUBLIC_THEOREMS = LEAN_FILES.flatMap((f) =>
  [...readLean(f).matchAll(/^theorem\s+(\w+)/gm)].map((mm) => ({ module: f.replace(".lean", ""), name: mm[1] })),
);

const V = (a, s, va, vs) => ({ totalAssets: BigInt(a), totalShares: BigInt(s), vAssets: BigInt(va), vShares: BigInt(vs) });
const op = (kind, amount) => ({ kind, amount: BigInt(amount) });

// ---------- static ----------

test("static: no sorry, custom axiom, native_decide or decide-heavy tricks in ShareMath/*.lean", () => {
  for (const f of LEAN_FILES) {
    const src = readLean(f);
    assert.doesNotMatch(src, /\bsorry\b/, f);
    assert.doesNotMatch(src, /^\s*axiom\b/m, f);
    assert.doesNotMatch(src, /native_decide|ofReduceBool|trustCompiler/, f);
  }
});

test("static: ShareMath.lean imports every module", () => {
  const root = fs.readFileSync(path.join(PKG_ROOT, "ShareMath.lean"), "utf8");
  for (const f of LEAN_FILES) assert.match(root, new RegExp(`^import ShareMath\\.${f.replace(".lean", "")}$`, "m"));
});

test("static: SHARE_MATH_THEOREMS matches the public theorem declarations exactly", () => {
  const fromLean = PUBLIC_THEOREMS.map((x) => `${x.module}.${x.name}`).sort();
  const fromJs = SM.SHARE_MATH_THEOREMS.map((x) => `${x.module}.${x.name}`).sort();
  assert.deepEqual(fromJs, fromLean);
  assert.equal(SM.SHARE_MATH_THEOREMS.length, 17);
});

for (const crate of ["rust-core", "anchor"]) {
  test(`static: every // @lean-theorem in ${crate} resolves to a public theorem`, () => {
    const rs = fs.readFileSync(path.join(PKG_ROOT, crate, "src", "lib.rs"), "utf8");
    const refs = [...rs.matchAll(/\/\/\s*@lean-theorem\s+ShareMath\.(\w+)/g)].map((mm) => mm[1]);
    assert.ok(refs.length >= 5);
    const names = new Set(PUBLIC_THEOREMS.map((x) => x.name));
    for (const r of refs) assert.ok(names.has(r), `dangling annotation ${r}`);
  });
}

test("static: anchor declare_id! is Base58 for 32 bytes, handlers delegate to share_math_core, anchor-lang pinned", () => {
  const rs = fs.readFileSync(path.join(PKG_ROOT, "anchor", "src", "lib.rs"), "utf8");
  const id = rs.match(/declare_id!\("(\w+)"\)/)[1];
  const ALPHA = "123456789ABCDEFGHJKLMNPQRSTUVWXYZabcdefghijkmnopqrstuvwxyz";
  let n = 0n;
  for (const ch of id) {
    const i = ALPHA.indexOf(ch);
    assert.ok(i >= 0, `invalid Base58 char ${ch}`);
    n = n * 58n + BigInt(i);
  }
  const lead = id.match(/^1*/)[0].length;
  assert.equal(lead + Math.ceil(n.toString(16).length / 2), 32);
  for (const fn of ["deposit", "mint", "withdraw", "redeem"]) assert.ok(rs.includes(`sm::${fn}(`), `handler ${fn} must call sm::${fn}`);
  assert.match(fs.readFileSync(path.join(PKG_ROOT, "anchor", "Cargo.toml"), "utf8"), /anchor-lang = "=0\.31\.1"/);
  assert.match(rs, /let authority = ctx\.accounts\.authority\.key\(\);\s*init_vault\(&mut ctx\.accounts\.vault, authority,/, "initialize must store the signer as authority");
});

// ---------- kernel ----------

test("kernel: lake build passes and every public theorem uses only propext, Classical.choice, Quot.sound", () => {
  const build = run(bin("lake"), ["build"]);
  assert.equal(build.status, 0, build.stdout + build.stderr);
  const tmp = path.join(os.tmpdir(), `sharemath-axioms-${process.pid}.lean`);
  fs.writeFileSync(tmp, ["import ShareMath", ...PUBLIC_THEOREMS.map((x) => `#print axioms ShareMath.${x.name}`)].join("\n"));
  const out = run(bin("lake"), ["env", "lean", tmp]);
  fs.rmSync(tmp, { force: true });
  assert.equal(out.status, 0, out.stdout + out.stderr);
  const allowed = new Set(["propext", "Classical.choice", "Quot.sound"]);
  for (const x of PUBLIC_THEOREMS) {
    const line = out.stdout.split(/\r?\n/).find((l) => l.includes(`'ShareMath.${x.name}'`));
    assert.ok(line, `no axiom line for ${x.name}`);
    const axioms = line.match(/\[(.*)\]/)?.[1].split(",").map((s) => s.trim()).filter(Boolean) ?? [];
    for (const a of axioms) assert.ok(allowed.has(a), `${x.name} uses ${a}`);
  }
});

// Limit: each mutation file is a self-contained hand-written copy of the share-math definitions, not an import of
// the production ShareMath module. A rejection shows the theorem statements bite on that copy. Nothing here checks
// that the copy and `ShareMath/*.lean` stay identical; a later round can switch these tests to patch production code.
const MUTATION_BLOCK = /(-- MUTATION BEGIN\r?\n)([\s\S]*?)(\r?\n-- MUTATION END)/;

/** Line ranges [start, end] (1-based) of each top-level `theorem` in a Lean source. */
function theoremRanges(src) {
  const lines = src.split(/\r?\n/);
  const ranges = {};
  lines.forEach((l, i) => {
    const mm = l.match(/^theorem\s+(\w+)/);
    if (!mm) return;
    let j = i + 1;
    while (j < lines.length && !/^(theorem|def|end|example|structure|--|\/-)/.test(lines[j])) j++;
    ranges[mm[1]] = [i + 1, j];
  });
  return ranges;
}

const leanErrors = (out, file) =>
  [...(out.stdout + out.stderr).matchAll(/^(.*?):(\d+):\d+: error/gm)].map((mm) => ({ file: mm[1], line: Number(mm[2]) }));

for (const mut of SM.SHARE_MATH_MUTATIONS) {
  test(`mutation: ${mut.id} compiles with the correct definition and is rejected inside the intended proof`, () => {
    const mutated = fs.readFileSync(path.join(PKG_ROOT, mut.mutationFile), "utf8");
    const block = mutated.match(MUTATION_BLOCK);
    assert.ok(block, "mutation markers missing");
    assert.equal(mutated.split("-- MUTATION BEGIN").length, 2, "exactly one mutation block");
    assert.notEqual(block[2].replace(/\r/g, ""), mut.safeBlock, "mutation block equals the baseline");

    // positive control: same file, same `lean` invocation, only the marked block restored
    const dir = fs.mkdtempSync(path.join(os.tmpdir(), "sharemath-baseline-"));
    const baselinePath = path.join(dir, path.basename(mut.mutationFile));
    fs.writeFileSync(baselinePath, mutated.replace(MUTATION_BLOCK, (_, a, _b, c) => a + mut.safeBlock + c));
    const base = run(bin("lean"), [baselinePath]);
    fs.rmSync(dir, { recursive: true, force: true });
    assert.equal(base.status, 0, `baseline must compile (toolchain or proof problem):\n${base.stdout}${base.stderr}`);

    const out = run(bin("lean"), [path.join(PKG_ROOT, mut.mutationFile)]);
    assert.notEqual(out.status, 0, `${mut.id} was accepted`);
    const errs = leanErrors(out);
    assert.ok(errs.length > 0, `no located Lean error:\n${out.stdout}${out.stderr}`);
    const ranges = theoremRanges(mutated);
    for (const name of mut.brokenTheorems) assert.ok(ranges[name], `theorem ${name} not in file`);
    for (const e of errs) {
      assert.ok(e.file.endsWith(path.basename(mut.mutationFile)), `error in another file: ${e.file}`);
      assert.ok(
        mut.brokenTheorems.some((n) => e.line >= ranges[n][0] && e.line <= ranges[n][1]),
        `error at line ${e.line} is outside ${mut.brokenTheorems.join(", ")}`,
      );
    }
    for (const n of mut.brokenTheorems)
      assert.ok(errs.some((e) => e.line >= ranges[n][0] && e.line <= ranges[n][1]), `${n} was not rejected`);
    assert.ok(PUBLIC_THEOREMS.some((x) => `ShareMath.${x.name}` === mut.brokenTheorem));
  });
}

test("mutation: every file in mutations/ is catalogued", () => {
  const files = fs.readdirSync(path.join(PKG_ROOT, "mutations")).map((f) => `mutations/${f}`).sort();
  assert.deepEqual(SM.SHARE_MATH_MUTATIONS.map((x) => x.mutationFile).sort(), files);
  assert.ok(files.length >= 4);
});

// ---------- differential against Lean #eval ----------

function vectors() {
  const out = [];
  let seed = 0x2545f4914f6cdd1dn;
  const next = (mod) => {
    seed ^= (seed << 13n) & 0xffffffffffffffffn;
    seed ^= seed >> 7n;
    seed ^= (seed << 17n) & 0xffffffffffffffffn;
    return seed % mod;
  };
  const edge = [0n, 1n, 2n, (1n << 64n) - 1n, 1n << 96n, (1n << 128n) - 1n];
  for (const a of edge) for (const b of edge.slice(0, 4)) out.push([a, b, 1n, 1n, 1n]);
  for (let i = 0; i < 120; i++) {
    const big = i % 4 === 0 ? 1n << 70n : 1000n;
    out.push([next(big), next(big), next(big), 1n + next(20n), 1n + next(2000n)]);
  }
  return out;
}

test("differential: JS mirror equals Lean definitions on 144 vectors (#eval)", () => {
  const vs = vectors();
  const lit = vs.map((v) => `(${v.join(", ")})`).join(",\n  ");
  const src = `import ShareMath
open ShareMath
def enc : Option (Vault × Nat) → List Nat
  | some (v, x) => [v.totalAssets, v.totalShares, x]
  | none => []
def encN : Option Nat → List Nat
  | some x => [x]
  | none => []
def row (x : Nat × Nat × Nat × Nat × Nat) : List (List Nat) :=
  let (n, A, S, va, vs) := x
  let v : Vault := ⟨A, S, va, vs⟩
  [[previewDeposit n A S va vs, previewMint n A S va vs, previewWithdraw n A S va vs, previewRedeem n A S va vs],
   enc (deposit v n), enc (mint v n), enc (withdraw v n), enc (redeem v n),
   encN (mulDivFloorChecked n A (S + 1)), encN (mulDivCeilChecked n A (S + 1))]
#eval IO.println (toString ([
  ${lit}
].map row))
`;
  const tmp = path.join(os.tmpdir(), `sharemath-diff-${process.pid}.lean`);
  fs.writeFileSync(tmp, src);
  const out = run(bin("lake"), ["env", "lean", tmp]);
  fs.rmSync(tmp, { force: true });
  assert.equal(out.status, 0, out.stdout + out.stderr);
  // quote every number so values above 2^53 survive JSON.parse
  const lean = JSON.parse(out.stdout.trim().replace(/(\d+)/g, '"$1"'));
  const enc = (r, key) => (r ? [r.vault.totalAssets, r.vault.totalShares, r[key]] : []);
  const encN = (x) => (x === null ? [] : [x]);
  vs.forEach(([n, A, S, va, vsh], i) => {
    const v = V(A, S, va, vsh);
    const js = [
      [SM.previewDeposit(v, n), SM.previewMint(v, n), SM.previewWithdraw(v, n), SM.previewRedeem(v, n)],
      enc(SM.deposit(v, n), "shares"),
      enc(SM.mint(v, n), "assets"),
      enc(SM.withdraw(v, n), "shares"),
      enc(SM.redeem(v, n), "assets"),
      encN(SM.mulDivFloorChecked(n, A, S + 1n)),
      encN(SM.mulDivCeilChecked(n, A, S + 1n)),
    ].map((r) => r.map(String));
    assert.deepEqual(js, lean[i], `vector ${i}: ${[n, A, S, va, vsh]}`);
  });
});

// ---------- shared Lean-generated vectors (read by this file and by rust-core's cargo tests) ----------

const VECTORS_FILE = path.join(PKG_ROOT, "test", "vectors.txt");
const U64MAX = (1n << 64n) - 1n;

/** u64 inputs only (rust-core's domain), including zero denominators and overflow edges. */
function u64Vectors() {
  const out = [];
  const edge = [0n, 1n, 2n, 3n, 1n << 32n, U64MAX - 1n, U64MAX];
  for (const n of edge) for (const A of edge) for (const S of [0n, 1n, U64MAX]) for (const [va, vs] of [[0n, 0n], [1n, 1n], [1n, 1000n], [U64MAX, U64MAX]])
    out.push([n, A, S, va, vs]);
  let seed = 0x9e3779b97f4a7c15n;
  const next = (mod) => {
    seed ^= (seed << 13n) & U64MAX;
    seed ^= seed >> 7n;
    seed ^= (seed << 17n) & U64MAX;
    return seed % mod;
  };
  for (let i = 0; i < 300; i++) {
    const big = [1000n, 1n << 40n, U64MAX + 1n][i % 3];
    out.push([next(big), next(big), next(big), next(1n << BigInt(i % 64)), 1n + next(1n << BigInt(i % 64))]);
  }
  return out;
}

function generateVectorsWithLean() {
  const lit = u64Vectors().map((v) => `(${v.join(", ")})`).join(",\n  ");
  const src = `import ShareMath
open ShareMath
def o : Option Nat → String
  | some x => toString x
  | none => "-"
def op : Option (Vault × Nat) → String
  | some (v, x) => s!"{v.totalAssets} {v.totalShares} {x}"
  | none => "-"
def row (x : Nat × Nat × Nat × Nat × Nat) : String :=
  let (n, A, S, va, vs) := x
  let v : Vault := ⟨A, S, va, vs⟩
  s!"{n} {A} {S} {va} {vs} ; {o (mulDivFloorChecked n (S + vs) (A + va))} {o (mulDivCeilChecked n (A + va) (S + vs))} {o (mulDivCeilChecked n (S + vs) (A + va))} {o (mulDivFloorChecked n (A + va) (S + vs))} ; {op (deposit v n)} ; {op (mint v n)} ; {op (withdraw v n)} ; {op (redeem v n)}"
#eval IO.println (String.intercalate "\\n" ([
  ${lit}
].map row))
`;
  const tmp = path.join(os.tmpdir(), `sharemath-vectors-${process.pid}.lean`);
  fs.writeFileSync(tmp, src);
  const out = run(bin("lake"), ["env", "lean", tmp]);
  fs.rmSync(tmp, { force: true });
  assert.equal(out.status, 0, out.stdout + out.stderr);
  const header =
    "# Generated by test/share-math.test.mjs from Lean (#eval over ShareMath). Do not edit.\n" +
    "# n A S vA vS ; previewDeposit previewMint previewWithdraw previewRedeem (checked u64/u128, - = none) ; deposit ; mint ; withdraw ; redeem (A' S' x, - = none)\n";
  return header + out.stdout.replace(/\r/g, "").trim() + "\n";
}

test("vectors: test/vectors.txt is exactly what Lean generates now (UPDATE_VECTORS=1 rewrites it)", () => {
  const fresh = generateVectorsWithLean();
  if (process.env.UPDATE_VECTORS === "1") fs.writeFileSync(VECTORS_FILE, fresh);
  assert.equal(fs.readFileSync(VECTORS_FILE, "utf8").replace(/\r/g, ""), fresh);
});

test("vectors: JS mirror agrees with every Lean vector", () => {
  const rows = fs.readFileSync(VECTORS_FILE, "utf8").split(/\r?\n/).filter((l) => l && !l.startsWith("#"));
  assert.ok(rows.length > 400);
  const o = (x) => (x === null ? "-" : String(x));
  const opS = (r, k) => (r ? `${r.vault.totalAssets} ${r.vault.totalShares} ${r[k]}` : "-");
  for (const line of rows) {
    const [inp] = line.split(" ; ");
    const [n, A, S, va, vs] = inp.split(" ").map(BigInt);
    const v = V(A, S, va, vs);
    const js = [
      inp,
      [SM.mulDivFloorChecked(n, S + vs, A + va), SM.mulDivCeilChecked(n, A + va, S + vs), SM.mulDivCeilChecked(n, S + vs, A + va), SM.mulDivFloorChecked(n, A + va, S + vs)].map(o).join(" "),
      opS(SM.deposit(v, n), "shares"),
      opS(SM.mint(v, n), "assets"),
      opS(SM.withdraw(v, n), "shares"),
      opS(SM.redeem(v, n), "assets"),
    ].join(" ; ");
    assert.equal(js, line);
  }
});

// ---------- unit: worked values (same numbers as Lean examples and rust-core tests) ----------

/** Unprotected formula: zero-share deposits are accepted (the allow_zero_share_deposit mutation). */
function depositUnprotected(v, assets) {
  const shares = SM.previewDeposit(v, assets);
  return { vault: { ...v, totalAssets: v.totalAssets + assets, totalShares: v.totalShares + shares }, shares };
}

test("Astra 6-victim sequence: unprotected formula is exploitable, protected deposit rejects every victim", () => {
  const start = SM.emptyVault(1n, 1n);
  // unprotected
  let u = depositUnprotected(start, 1n);
  assert.equal(u.shares, 1n);
  let uv = SM.donate(u.vault, 3n);
  for (let i = 0; i < 6; i++) {
    const r = depositUnprotected(uv, 1n);
    assert.equal(r.shares, 0n, "victim gets 0 shares");
    uv = r.vault;
  }
  assert.equal(SM.redeem(uv, 1n).assets, 5n, "attacker redeems 5 for a cost of 4");
  // protected
  const p = SM.runOps(start, [op("deposit", 1), op("donate", 3)]);
  assert.deepEqual(p, V(4, 1, 1, 1));
  for (let i = 0; i < 6; i++) assert.equal(SM.deposit(p, 1n), null);
  assert.deepEqual(SM.runOps(p, Array(6).fill(op("deposit", 1))), p);
  assert.deepEqual(SM.redeem(p, 1n), { vault: V(2, 0, 1, 1), assets: 2n });
});

test("documented limit: offset 1 is still exploitable by victims who each get 1 share at a large loss", () => {
  const v = SM.runOps(SM.emptyVault(1n, 1n), [2, 1, 2, 2, 3, 3].map((x, i) => op(i === 1 ? "donate" : "deposit", x)));
  assert.deepEqual(v, V(13, 6, 1, 1));
  assert.equal(SM.redeem(v, 2n).assets, 4n, "attacker cost 3, redeems 4");
});

test("zero-offset witness (externally bootstrapped classic vault, assumed start (1, 1)): donate 3, victim 7 gets 1 share, attacker redeems 5", () => {
  const v = SM.donate(V(1, 1, 0, 0), 3n);
  const r = SM.deposit(v, 7n);
  assert.deepEqual(r, { vault: V(11, 2, 0, 0), shares: 1n });
  assert.deepEqual(SM.redeem(r.vault, 1n), { vault: V(6, 1, 0, 0), assets: 5n });
});

test("mutation counterexamples hold numerically", () => {
  const v = V(10, 1, 1, 1);
  // deposit_rounds_up: ceil(1*2/11) = 1 share, redeem it from (11, 2) for 4 > 1
  assert.equal(SM.mulDivCeil(1n, 2n, 11n), 1n);
  assert.equal(SM.previewRedeem(V(11, 2, 1, 1), 1n), 4n);
  // withdraw_rounds_down: floor(5*2/11) = 0 shares burned
  assert.equal(SM.mulDivFloor(5n, 2n, 11n), 0n);
  assert.equal(SM.previewWithdraw(v, 5n), 1n);
  // redeem_rounds_up: ceil(1*11/3) = 4 from (10, 2), price 22 > 21 after
  assert.equal(SM.mulDivCeil(1n, 11n, 3n), 4n);
  assert.ok(11n * 2n > 7n * 3n);
});

test("boundaries: checked mulDiv at 0, 1, 2^64-1, 2^96, 2^128-1", () => {
  const M = (1n << 64n) - 1n;
  assert.equal(SM.mulDivFloorChecked(M, M, M), M);
  assert.equal(SM.mulDivCeilChecked(M, M, M), M);
  assert.equal(SM.mulDivFloorChecked(M, M, 1n), null);
  assert.equal(SM.mulDivFloorChecked(1n, 1n, 0n), null);
  assert.equal(SM.mulDivFloorChecked((1n << 128n) - 1n, 1n, 1n << 64n), M);
  assert.equal(SM.mulDivFloorChecked(1n << 128n, 1n, 1n << 70n), null);
  assert.equal(SM.mulDivCeilChecked(1n << 96n, 1n << 31n, 3n), null);
  assert.equal(SM.mulDivCeilChecked(1n << 96n, 1n << 31n, (1n << 64n) - 1n), (1n << 63n) + 1n);
  assert.equal(SM.mulDivCeilChecked(0n, 0n, 1n), 0n);
});

test("input validation: negative or non-BigInt values are rejected at every public boundary", () => {
  const ok = V(10, 5, 1, 1);
  const bad = [
    () => SM.mulDivFloor(-1n, 1n, 1n),
    () => SM.mulDivCeil(1n, -1n, 1n),
    () => SM.mulDivFloorChecked(-1n, 1n, 1n),
    () => SM.mulDivCeilChecked(1n, 1n, -1n),
    () => SM.previewDeposit(ok, -1n),
    () => SM.previewMint(ok, -1n),
    () => SM.previewWithdraw(ok, -1n),
    () => SM.previewRedeem(ok, -1n),
    () => SM.deposit(SM.emptyVault(1n, 1n), -1n),
    () => SM.mint(ok, -5n),
    () => SM.withdraw(ok, -1n),
    () => SM.redeem(ok, -1n),
    () => SM.donate(ok, -1n),
    () => SM.emptyVault(-1n, 1n),
    () => SM.deposit({ ...ok, totalAssets: -3n }, 1n),
    () => SM.redeem({ ...ok, vShares: -1n }, 1n),
    () => SM.applyOp(ok, op("deposit", -1)),
    () => SM.runOps({ ...ok, totalShares: -1n }, []),
  ];
  for (const f of bad) assert.throws(f, RangeError, f.toString());
  assert.throws(() => SM.deposit(ok, 1), TypeError);
  assert.throws(() => SM.mulDivFloor(1, 1n, 1n), TypeError);
  assert.throws(() => SM.deposit({ ...ok, totalShares: 5 }, 1n), TypeError);
  assert.throws(() => SM.deposit(null, 1n), TypeError);
  assert.equal(SM.mulDivFloorChecked(0n, 0n, 1n), 0n);
});

test("property: share price never falls over 20,000 random ops (mirrors trace_preserves_share_price)", () => {
  let seed = 12345;
  const rnd = (n) => ((seed = (seed * 1103515245 + 12345) % 2147483648), seed % n);
  for (const off of [1n, 1000n]) {
    let v = SM.emptyVault(1n, off);
    for (let i = 0; i < 10000; i++) {
      const kinds = ["deposit", "mint", "withdraw", "redeem", "donate"];
      const n = v.totalShares + v.totalAssets + 1n;
      const next = SM.applyOp(v, { kind: kinds[rnd(5)], amount: BigInt(rnd(Number(n > 100000n ? 100000n : n))) });
      assert.ok((v.totalAssets + v.vAssets) * (next.totalShares + next.vShares) <= (next.totalAssets + next.vAssets) * (v.totalShares + v.vShares));
      assert.ok(next.totalShares * next.vAssets <= next.totalAssets * next.vShares, "ratio invariant");
      v = next;
    }
  }
});

// ---------- rust-core ----------

const hasCargo = run("cargo", ["--version"]).status === 0;
test("rust-core: cargo test passes", { skip: !hasCargo && "cargo not installed" }, () => {
  const out = run("cargo", ["test", "--quiet"], { cwd: path.join(PKG_ROOT, "rust-core") });
  assert.equal(out.status, 0, out.stdout + out.stderr);
  assert.match(out.stdout, /6 passed/);
});

test("anchor: cargo test passes (anchor-lang =0.31.1, handlers call rust-core)", { skip: !hasCargo && "cargo not installed" }, () => {
  const out = run("cargo", ["test", "--quiet"], { cwd: path.join(PKG_ROOT, "anchor"), timeout: 900000 });
  assert.equal(out.status, 0, out.stdout + out.stderr);
  assert.match(out.stdout, /8 passed/);
});

// ---------- contract ----------

test("contract: registry manifest and package.json agree with the package", () => {
  const manifest = JSON.parse(fs.readFileSync(path.join(REPO_ROOT, "registry", "manifests", "share-math.json"), "utf8"));
  const reference = JSON.parse(fs.readFileSync(path.join(REPO_ROOT, "registry", "manifests", "vault-specs.json"), "utf8"));
  assert.deepEqual(Object.keys(manifest).sort(), Object.keys(reference).sort());
  const pkg = JSON.parse(fs.readFileSync(path.join(PKG_ROOT, "package.json"), "utf8"));
  assert.equal(manifest.slug, "share-math");
  assert.equal(manifest.packageName, pkg.name);
  assert.equal(manifest.tier, "core");
  assert.equal(manifest.category, "vault");
  assert.equal(manifest.lean.rootModule, "ShareMath");
  assert.equal(manifest.lean.requiresMathlib, false);
  assert.equal(manifest.lean.toolchain, SM.LEAN_TOOLCHAIN);
  assert.equal(fs.readFileSync(path.join(PKG_ROOT, "lean-toolchain"), "utf8").trim(), SM.LEAN_TOOLCHAIN);
  assert.deepEqual(pkg.dependencies ?? {}, {});
});
