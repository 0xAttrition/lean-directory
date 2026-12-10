// ProgramData header and ELF64 extent: JS mirror tests, property tests over generated ELF headers,
// the real mainnet fixtures, #print axioms, and the JS-vs-Lean differential run (lake exe borsh-diff).
import test from "node:test";
import assert from "node:assert/strict";
import { createHash } from "node:crypto";
import { mkdtempSync, readFileSync, rmSync, writeFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { homedir, tmpdir } from "node:os";
import { delimiter, dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import { decodeProgramDataHeader, elfExtent, BORSH_THEOREMS } from "../src/index.mjs";

const PKG_ROOT = dirname(dirname(fileURLToPath(import.meta.url)));
const CORPUS = JSON.parse(readFileSync(join(PKG_ROOT, "test/fixtures/programdata-corpus.json"), "utf8"));
const DEPLOYED = JSON.parse(readFileSync(join(PKG_ROOT, "../../registry/deployed-programs.json"), "utf8"));
const ELAN_BIN = join(homedir(), ".elan", "bin");
const LAKE = process.platform === "win32" ? join(ELAN_BIN, "lake.exe") : "lake";
const ENV = { ...process.env, PATH: `${ELAN_BIN}${delimiter}${process.env.PATH ?? ""}` };
const lake = (args) => spawnSync(LAKE, args, { cwd: PKG_ROOT, env: ENV, encoding: "utf8", maxBuffer: 64 * 1024 * 1024 });

/** A fixture account as full bytes: listed chunks at their offsets, zero elsewhere. */
export function corpusBytes(p) {
  const out = new Uint8Array(p.length);
  for (const c of p.chunks) out.set(Buffer.from(c.base64, "base64"), c.offset);
  return out;
}

function prng(seed) {
  let s = seed >>> 0;
  return (n) => { s = (Math.imul(s, 1664525) + 1013904223) >>> 0; return s % n; };
}

/**
 * A random valid ELF64 LE image. Returns { bytes, expected } where expected is the extent the
 * generator itself placed: the largest end of the header, either table, a PT_LOAD or a section.
 */
function genElf(rand, { overlap = false } = {}) {
  const phnum = rand(5), shnum = rand(8);
  const parts = [];
  // Half the images put the header tables first, so a segment or section sets the extent.
  const tablesFirst = !overlap && rand(2) === 0;
  const base = tablesFirst ? 64 + phnum * 56 + shnum * 64 : 64;
  const segs = Array.from({ length: phnum }, () => ({ type: rand(3) === 0 ? 2 : 1, off: base + rand(4000), size: rand(3000) }));
  const secs = Array.from({ length: shnum }, () => ({ type: [0, 1, 3, 8, 1][rand(5)], off: base + rand(4000), size: rand(3000) }));
  let expected = 64;
  for (const s of segs) if (s.type === 1) expected = Math.max(expected, s.off + s.size);
  for (const s of secs) if (s.type !== 8) expected = Math.max(expected, s.off + s.size);
  const phoff = phnum ? (overlap || tablesFirst ? 64 : expected + rand(64)) : 0;
  if (phnum) expected = Math.max(expected, phoff + phnum * 56);
  const shoff = shnum ? (overlap ? 64 + rand(32) : tablesFirst ? 64 + phnum * 56 : expected + rand(64)) : rand(2) * 999999; // shoff ignored when shnum = 0
  if (shnum) expected = Math.max(expected, shoff + shnum * 64);
  const bytes = new Uint8Array(expected + rand(3) * rand(100));
  const v = new DataView(bytes.buffer);
  bytes.set([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1], 0);
  v.setBigUint64(32, BigInt(phoff), true);
  v.setBigUint64(40, BigInt(shoff), true);
  v.setUint16(54, 56, true); v.setUint16(56, phnum, true);
  v.setUint16(58, 64, true); v.setUint16(60, shnum, true);
  segs.forEach((s, i) => { const e = phoff + i * 56; v.setUint32(e, s.type, true); v.setBigUint64(e + 8, BigInt(s.off), true); v.setBigUint64(e + 32, BigInt(s.size), true); v.setBigUint64(e + 40, BigInt(s.size + 5000), true); });
  secs.forEach((s, i) => { const e = shoff + i * 64; v.setUint32(e + 4, s.type, true); v.setBigUint64(e + 24, BigInt(s.off), true); v.setBigUint64(e + 32, BigInt(s.size), true); });
  parts.push(bytes);
  return { bytes, expected };
}

/** Malformed and edge-case inputs shared by the property tests and the differential corpus. */
function malformed() {
  const rand = prng(0xe1f64);
  const cases = [];
  const base = genElf(rand).bytes;
  const set = (f) => { const b = Uint8Array.from(base); f(b, new DataView(b.buffer)); return b; };
  cases.push(["elf32", set((b) => { b[4] = 1; })]);
  cases.push(["big-endian", set((b) => { b[5] = 2; })]);
  cases.push(["bad-magic", set((b) => { b[1] = 0x46; })]);
  cases.push(["short-63", base.subarray(0, 63)]);
  cases.push(["empty", new Uint8Array(0)]);
  cases.push(["truncated", base.subarray(0, base.length - 1 - (base.length > 200 ? 100 : 0))]);
  cases.push(["huge-shoff", set((_, v) => { v.setUint16(60, 1, true); v.setBigUint64(40, 0xfffffffffffffff0n, true); })]);
  cases.push(["huge-segment", set((_, v) => { v.setUint16(56, 1, true); v.setBigUint64(32, 64n, true); v.setUint32(64, 1, true); v.setBigUint64(72, 0xffffffffffffffffn, true); v.setBigUint64(96, 2n, true); })]);
  cases.push(["small-phent", set((_, v) => { v.setUint16(56, 1, true); v.setUint16(54, 55, true); })]);
  cases.push(["small-shent", set((_, v) => { v.setUint16(60, 1, true); v.setUint16(58, 63, true); })]);
  const pd = (tag, opt, len = 45) => { const b = new Uint8Array(len); const v = new DataView(b.buffer); v.setUint32(0, tag, true); v.setBigUint64(4, 123456789n, true); b[12] = opt; b.fill(7, 13, 45); return b; };
  cases.push(["pd-tag-2", pd(2, 1)]);
  cases.push(["pd-option-2", pd(3, 2)]);
  cases.push(["pd-short-44", pd(3, 1).subarray(0, 44)]);
  cases.push(["pd-ok-frozen-with-stale-key", pd(3, 0)]);
  cases.push(["pd-ok-authority-then-elf", (() => { const h = pd(3, 1); const e = genElf(rand).bytes; const b = new Uint8Array(45 + e.length + 10); b.set(h); b.set(e, 45); return b; })()]);
  return cases;
}

/**
 * A small synthetic ELF64 header image for the fuzz set: random table counts (zero included),
 * entry sizes (some too small), offsets (some at or near 2^64 so sums pass 64 bits), PT_LOAD and
 * NOBITS entries, then sometimes wrong magic, class or data, or a truncated tail. Half get a
 * ProgramData header in front with a random tag and option byte.
 */
function fuzzInput(rand) {
  const pick = (xs) => xs[rand(xs.length)];
  const len = 64 + rand(1500);
  const b = new Uint8Array(len);
  const v = new DataView(b.buffer);
  const u64 = (o, x) => { if (o + 8 <= len) v.setBigUint64(o, BigInt.asUintN(64, BigInt(x)), true); };
  const u32 = (o, x) => { if (o + 4 <= len) v.setUint32(o, x, true); };
  const big = () => pick([0xffffffffffffffffn, 0xfffffffffffffff0n, 1n << 63n, (1n << 64n) - BigInt(len), BigInt(rand(2 ** 31)) << 32n]);
  const off = () => (rand(12) === 0 ? big() : rand(len + 200));
  b.set([0x7f, 0x45, 0x4c, 0x46, 2, 1, 1], 0);
  const phnum = pick([0, 0, 1, 2, 3, 4]), shnum = pick([0, 0, 1, 3, 5, 6]);
  const phent = pick([56, 56, 56, 55, 64, 0, rand(100)]), shent = pick([64, 64, 64, 63, 80, 0, rand(120)]);
  const phoff = rand(10) === 0 ? big() : 64 + rand(Math.max(1, len - 64));
  const shoff = rand(10) === 0 ? big() : 64 + rand(Math.max(1, len - 64));
  u64(32, phoff); u64(40, shoff);
  v.setUint16(54, phent, true); v.setUint16(56, phnum, true); v.setUint16(58, shent, true); v.setUint16(60, shnum, true);
  for (let i = 0; i < phnum && typeof phoff === "number"; i++) {
    const e = phoff + i * phent;
    u32(e, pick([1, 1, 1, 2, 0])); u64(e + 8, off()); u64(e + 32, rand(8) === 0 ? big() : rand(600));
  }
  for (let i = 0; i < shnum && typeof shoff === "number"; i++) {
    const e = shoff + i * shent;
    u32(e + 4, pick([1, 3, 8, 0])); u64(e + 24, off()); u64(e + 32, rand(8) === 0 ? big() : rand(600));
  }
  const m = rand(20);
  if (m === 0) b[rand(4)] ^= 1 + rand(255);
  else if (m === 1) b[4] = pick([0, 1, 3]);
  else if (m === 2) b[5] = pick([0, 2]);
  let elf = rand(6) === 0 ? b.subarray(0, rand(len)) : b;
  if (rand(2)) return elf;
  const pd = new Uint8Array(45 + elf.length);
  const pv = new DataView(pd.buffer);
  pv.setUint32(0, pick([3, 3, 3, 3, 2, 0x03000000]), true);
  pv.setBigUint64(4, BigInt(rand(2 ** 31)) * BigInt(rand(2 ** 31) + 1), true);
  pd[12] = pick([0, 0, 1, 1, 2, 255]);
  for (let i = 13; i < 45; i++) pd[i] = rand(256);
  pd.set(elf, 45);
  return rand(15) === 0 ? pd.subarray(0, rand(45)) : pd;
}

const hex = (b) => Buffer.from(b).toString("hex");

/** The JS side of the differential line, in the exact format BorshDiff.lean prints. */
function jsLine(path, b) {
  const h = decodeProgramDataHeader(b.subarray(0, Math.min(45, b.length)));
  const pd = h ? `slot=${h.slot} authority=${h.authority ? hex(h.authority) : "none"}` : "none";
  const ext = (x) => (x === null ? "none" : String(x));
  return `${path}\t${pd}\t${ext(elfExtent(b.subarray(Math.min(45, b.length))))}\t${ext(elfExtent(b))}`;
}

test("ProgramData mirror: decodes authority, frozen, and ignores the stale key after a 0 tag", () => {
  const b = new Uint8Array(60);
  const v = new DataView(b.buffer);
  v.setUint32(0, 3, true); v.setBigUint64(4, 0xfffffffffffffffen, true); b[12] = 1; b.fill(9, 13, 45);
  assert.deepEqual(decodeProgramDataHeader(b), { slot: 0xfffffffffffffffen, authority: new Uint8Array(32).fill(9) });
  b[12] = 0;
  assert.deepEqual(decodeProgramDataHeader(b), { slot: 0xfffffffffffffffen, authority: null });
});

test("ProgramData mirror rejects short input, tag other than 3, option tag above 1", () => {
  for (const [name, bytes] of malformed().filter(([n]) => /^pd-(tag|option|short)/.test(n))) {
    assert.equal(decodeProgramDataHeader(bytes), null, name);
  }
  for (const tag of [0, 1, 2, 4, 0x03000000]) {
    const b = new Uint8Array(45); new DataView(b.buffer).setUint32(0, tag, true);
    assert.equal(decodeProgramDataHeader(b), null, `tag ${tag}`);
  }
  for (let opt = 2; opt < 256; opt += 17) {
    const b = new Uint8Array(45); b[0] = 3; b[12] = opt;
    assert.equal(decodeProgramDataHeader(b), null, `option ${opt}`);
  }
});

test("ELF extent: 500 generated valid images (random tables, overlapping tables, NOBITS) give the placed extent", () => {
  const rand = prng(20261209);
  for (let i = 0; i < 500; i++) {
    const { bytes, expected } = genElf(rand, { overlap: i % 4 === 3 });
    const got = elfExtent(bytes);
    if (i % 4 === 3) {
      // Overlapping tables: the generator's bookkeeping assumes disjoint writes, so only bounds hold.
      assert.ok(got === null || (got >= 64 && got <= bytes.length), `case ${i}`);
    } else {
      assert.equal(got, expected, `case ${i}`);
      assert.ok(got <= bytes.length);
    }
    // Any truncation below the extent is rejected.
    if (got !== null && got > 64) assert.equal(elfExtent(bytes.subarray(0, got - 1)), null, `truncated case ${i}`);
  }
});

test("ELF extent rejects 32-bit, big-endian, bad magic, short, huge offsets and undersized entries", () => {
  for (const [name, bytes] of malformed().filter(([n]) => !n.startsWith("pd-"))) {
    assert.equal(elfExtent(bytes), null, name);
  }
});

test("real mainnet fixtures: extents fit, and match the pinned ELF sizes and hashes", () => {
  const pinned = new Map(DEPLOYED.programs.map((p) => [p.id, p]));
  assert.ok(CORPUS.programs.length >= 10);
  for (const p of CORPUS.programs) {
    const b = corpusBytes(p);
    const elf = b.subarray(p.elfOffset);
    const n = elfExtent(elf);
    assert.ok(n !== null && n <= elf.length, `${p.programId} extent ${n}`);
    if (p.elfOffset === 45) assert.notEqual(decodeProgramDataHeader(b), null, p.programId);
    const pin = pinned.get(p.programId);
    if (pin) {
      assert.equal(n, pin.elfBytes, `${p.programId} extent equals the pinned ELF size`);
      if (p.full) assert.equal(createHash("sha256").update(elf.subarray(0, n)).digest("hex"), pin.sha256, p.programId);
    }
  }
});

test("lake build passes and #print axioms shows only standard axioms for every theorem", () => {
  const build = lake(["build"]);
  assert.equal(build.status, 0, build.stdout + build.stderr);
  const dir = mkdtempSync(join(tmpdir(), "borsh-axioms-"));
  try {
    const file = join(dir, "Axioms.lean");
    writeFileSync(file, `import BorshLean\n${BORSH_THEOREMS.map((t) => `#print axioms ${t.qualifiedName}`).join("\n")}\n`);
    const r = lake(["env", "lean", file]);
    assert.equal(r.status, 0, r.stdout + r.stderr);
    const lines = r.stdout.trim().split(/\r?\n/);
    assert.equal(lines.length, BORSH_THEOREMS.length, r.stdout);
    for (const line of lines) {
      const axioms = line.match(/\[(.*)\]/)?.[1].split(",").map((s) => s.trim()) ?? [];
      assert.ok(/depends on axioms|does not depend on any axioms/.test(line), line);
      for (const a of axioms) assert.ok(["propext", "Quot.sound", "Classical.choice"].includes(a), line);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("differential: lake exe borsh-diff and the JS mirror agree byte for byte on the corpus", () => {
  const build = lake(["build", "borsh-diff"]);
  assert.equal(build.status, 0, build.stdout + build.stderr);
  const dir = mkdtempSync(join(tmpdir(), "borsh-diff-"));
  try {
    const rand = prng(7);
    const inputs = [
      ...CORPUS.programs.map((p) => [p.programId, corpusBytes(p)]),
      ...malformed(),
      ...Array.from({ length: 40 }, (_, i) => [`gen-${i}`, genElf(rand, { overlap: i % 5 === 0 }).bytes]),
    ];
    const files = inputs.map(([name, bytes]) => {
      const f = join(dir, `${name}.bin`);
      writeFileSync(f, bytes);
      return f;
    });
    const r = lake(["exe", "borsh-diff", ...files]);
    assert.equal(r.status, 0, r.stderr);
    const lean = r.stdout.trim().split(/\r?\n/);
    const js = files.map((f, i) => jsLine(f, inputs[i][1]));
    assert.equal(lean.length, js.length);
    for (let i = 0; i < js.length; i++) assert.equal(lean[i], js[i], `input ${inputs[i][0]}`);
    // The corpus exercises both answers of each function.
    assert.ok(js.some((l) => l.split("\t")[1] === "none") && js.some((l) => l.split("\t")[1] !== "none"));
    assert.ok(js.some((l) => l.split("\t")[3] === "none") && js.some((l) => l.split("\t")[3] !== "none"));
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});

test("differential fuzz: 12,000 seeded synthetic headers give identical lines from borsh-diff and the JS mirror", () => {
  const build = lake(["build", "borsh-diff"]);
  assert.equal(build.status, 0, build.stdout + build.stderr);
  const rand = prng(0x5eed2026);
  const inputs = Array.from({ length: 12000 }, () => fuzzInput(rand));
  const packed = Buffer.concat(inputs.flatMap((b) => { const n = Buffer.alloc(4); n.writeUInt32LE(b.length); return [n, Buffer.from(b)]; }));
  const dir = mkdtempSync(join(tmpdir(), "borsh-fuzz-"));
  try {
    const file = join(dir, "fuzz.bin");
    writeFileSync(file, packed);
    const r = lake(["exe", "borsh-diff", "--packed", file]);
    assert.equal(r.status, 0, r.stderr);
    const lean = r.stdout.trim().split(/\r?\n/);
    assert.equal(lean.length, inputs.length);
    const col = (i) => lean.map((l) => l.split("\t")[i]);
    for (let i = 0; i < inputs.length; i++) assert.equal(lean[i], jsLine(`#${i}`, inputs[i]), `fuzz input ${i}: ${hex(inputs[i].subarray(0, 128))}`);
    // The set reaches both answers of each column, not only rejections.
    for (const c of [1, 2, 3]) {
      const some = col(c).filter((x) => x !== "none").length;
      assert.ok(some > 500 && some < inputs.length - 500, `column ${c}: ${some} accepted`);
    }
  } finally {
    rmSync(dir, { recursive: true, force: true });
  }
});
