import test from "node:test";
import assert from "node:assert/strict";
import { readFileSync } from "node:fs";
import { spawnSync } from "node:child_process";
import { fileURLToPath } from "node:url";
import { dirname, join, delimiter } from "node:path";
import { homedir } from "node:os";

import {
  encodeU16LE,
  decodeU16LE,
  encodeU32LE,
  decodeU32LE,
  encodeU64LE,
  decodeU64LE,
  encodeCOptionPubkey,
  decodeCOptionPubkey,
  checkAnchorDiscriminator,
  BORSH_THEOREMS,
} from "../src/index.mjs";

const __dirname = dirname(fileURLToPath(import.meta.url));
const PKG_ROOT = dirname(__dirname);

const LEAN_FILES = [
  "BorshLean.lean",
  "BorshLean/Primitives.lean",
  "BorshLean/Solana.lean",
  "BorshLean/Solana/ProgramData.lean",
  "BorshLean/Elf64.lean",
];

function stripLeanComments(src) {
  let out = "";
  let i = 0;
  let blockDepth = 0;
  while (i < src.length) {
    if (blockDepth > 0) {
      if (src[i] === "/" && src[i + 1] === "-") {
        blockDepth += 1;
        i += 2;
      } else if (src[i] === "-" && src[i + 1] === "/") {
        blockDepth -= 1;
        i += 2;
      } else {
        i += 1;
      }
      continue;
    }
    if (src[i] === "/" && src[i + 1] === "-") {
      blockDepth = 1;
      i += 2;
    } else if (src[i] === "-" && src[i + 1] === "-") {
      while (i < src.length && src[i] !== "\n") i += 1;
    } else {
      out += src[i];
      i += 1;
    }
  }
  return out;
}

function makePrng(seed) {
  let state = seed >>> 0;
  return () => {
    state = (Math.imul(state, 1664525) + 1013904223) >>> 0;
    return state;
  };
}

test("u16 boundary values encode and decode in little-endian", () => {
  const cases = [
    [0, [0x00, 0x00]],
    [255, [0xff, 0x00]],
    [256, [0x00, 0x01]],
    [0x1234, [0x34, 0x12]],
    [65535, [0xff, 0xff]],
  ];
  for (const [value, expected] of cases) {
    const encoded = encodeU16LE(value);
    assert.equal(encoded.length, 2);
    assert.deepEqual([...encoded], expected);
    assert.equal(decodeU16LE(encoded), value);
  }
});

test("u32 boundary values encode and decode in little-endian", () => {
  const cases = [
    [0, [0x00, 0x00, 0x00, 0x00]],
    [255, [0xff, 0x00, 0x00, 0x00]],
    [65535, [0xff, 0xff, 0x00, 0x00]],
    [0x80000000, [0x00, 0x00, 0x00, 0x80]],
    [4294967295, [0xff, 0xff, 0xff, 0xff]],
  ];
  for (const [value, expected] of cases) {
    const encoded = encodeU32LE(value);
    assert.equal(encoded.length, 4);
    assert.deepEqual([...encoded], expected);
    assert.equal(decodeU32LE(encoded), value);
  }
});

test("u64 boundary values encode and decode in little-endian", () => {
  const cases = [
    [0n, [0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]],
    [255n, [0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]],
    [65535n, [0xff, 0xff, 0x00, 0x00, 0x00, 0x00, 0x00, 0x00]],
    [4294967295n, [0xff, 0xff, 0xff, 0xff, 0x00, 0x00, 0x00, 0x00]],
    [0x0102030405060708n, [0x08, 0x07, 0x06, 0x05, 0x04, 0x03, 0x02, 0x01]],
    [18446744073709551615n, [0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff, 0xff]],
  ];
  for (const [value, expected] of cases) {
    const encoded = encodeU64LE(value);
    assert.equal(encoded.length, 8);
    assert.deepEqual([...encoded], expected);
    assert.equal(decodeU64LE(encoded), value);
  }
  assert.equal(decodeU64LE(encodeU64LE(65535)), 65535n);
});

test("primitive decoders support non-zero offsets inside larger buffers", () => {
  const buf = new Uint8Array(20);
  buf.set(encodeU16LE(0xbeef), 2);
  buf.set(encodeU32LE(0xdeadcafe), 4);
  buf.set(encodeU64LE(0x1122334455667788n), 8);

  assert.equal(decodeU16LE(buf, 2), 0xbeef);
  assert.equal(decodeU32LE(buf, 4), 0xdeadcafe);
  assert.equal(decodeU64LE(buf, 8), 0x1122334455667788n);
});

test("primitive encoders reject out-of-range and non-integer inputs", () => {
  assert.throws(() => encodeU16LE(-1), RangeError);
  assert.throws(() => encodeU16LE(65536), RangeError);
  assert.throws(() => encodeU16LE(1.5), RangeError);

  assert.throws(() => encodeU32LE(-1), RangeError);
  assert.throws(() => encodeU32LE(4294967296), RangeError);
  assert.throws(() => encodeU32LE(Number.NaN), RangeError);

  assert.throws(() => encodeU64LE(-1n), RangeError);
  assert.throws(() => encodeU64LE(18446744073709551616n), RangeError);
  assert.throws(() => encodeU64LE(-1), RangeError);
  assert.throws(() => encodeU64LE(Number.MAX_SAFE_INTEGER + 1), RangeError);
  assert.throws(() => encodeU64LE("42"), TypeError);
});

test("primitive decoders reject truncated buffers and invalid offsets", () => {
  assert.throws(() => decodeU16LE(new Uint8Array(0)), RangeError);
  assert.throws(() => decodeU16LE(new Uint8Array(1)), RangeError);
  assert.throws(() => decodeU16LE(new Uint8Array(2), 1), RangeError);
  assert.throws(() => decodeU16LE(new Uint8Array(2), -1), RangeError);

  for (let len = 0; len < 4; len++) {
    assert.throws(() => decodeU32LE(new Uint8Array(len)), RangeError);
  }
  for (let len = 0; len < 8; len++) {
    assert.throws(() => decodeU64LE(new Uint8Array(len)), RangeError);
  }
  assert.throws(() => decodeU32LE([0, 0, 0, 0]), TypeError);
});

test("COptionPubkey None encodes to 36 zero bytes and decodes to null", () => {
  const encNull = encodeCOptionPubkey(null);
  const encUndef = encodeCOptionPubkey(undefined);
  assert.equal(encNull.length, 36);
  assert.equal(encUndef.length, 36);
  assert.ok(encNull.every((b) => b === 0));
  assert.deepEqual(encNull, encUndef);
  assert.equal(decodeCOptionPubkey(encNull), null);
});

test("COptionPubkey Some encodes tag [1,0,0,0] + 32-byte key and roundtrips", () => {
  const key = Uint8Array.from({ length: 32 }, (_, i) => (i * 7 + 3) & 0xff);
  const encoded = encodeCOptionPubkey(key);
  assert.equal(encoded.length, 36);
  assert.deepEqual([...encoded.slice(0, 4)], [1, 0, 0, 0]);
  assert.deepEqual([...encoded.slice(4)], [...key]);

  const decoded = decodeCOptionPubkey(encoded);
  assert.ok(decoded instanceof Uint8Array);
  assert.equal(decoded.length, 32);
  assert.deepEqual(decoded, key);
  assert.notEqual(decoded.buffer, encoded.buffer);
});

test("COptionPubkey supports offset decoding inside an SPL Mint-like buffer", () => {
  const key = Uint8Array.from({ length: 32 }, (_, i) => 255 - i);
  const account = new Uint8Array(82);
  account.set(encodeCOptionPubkey(key), 0);
  account.set(encodeCOptionPubkey(null), 46);

  assert.deepEqual(decodeCOptionPubkey(account, 0), key);
  assert.equal(decodeCOptionPubkey(account, 46), null);
});

test("COptionPubkey rejects malformed tags and truncated buffers", () => {
  const badTags = [2, 3, 255, 256, 0x01000000, 0xffffffff];
  for (const tag of badTags) {
    const buf = new Uint8Array(36);
    buf.set(encodeU32LE(tag), 0);
    assert.throws(() => decodeCOptionPubkey(buf), RangeError);
  }

  for (const len of [0, 3, 4, 35]) {
    assert.throws(() => decodeCOptionPubkey(new Uint8Array(len)), RangeError);
  }

  assert.throws(() => encodeCOptionPubkey(new Uint8Array(31)), RangeError);
  assert.throws(() => encodeCOptionPubkey(new Uint8Array(33)), RangeError);
  assert.throws(() => encodeCOptionPubkey("not-a-uint8array"), TypeError);
});

test("checkAnchorDiscriminator accepts matching 8-byte prefix and rejects mismatches", () => {
  const expected = Uint8Array.of(23, 183, 248, 55, 96, 216, 172, 96);
  const exact = Uint8Array.from(expected);
  const prefixed = new Uint8Array(24);
  prefixed.set(expected, 0);
  prefixed.set([1, 2, 3, 4], 8);

  assert.equal(checkAnchorDiscriminator(exact, expected), true);
  assert.equal(checkAnchorDiscriminator(prefixed, expected), true);
  assert.equal(checkAnchorDiscriminator(prefixed, [...expected]), true);

  const flipped = Uint8Array.from(prefixed);
  flipped[7] ^= 1;
  assert.equal(checkAnchorDiscriminator(flipped, expected), false);
});

test("checkAnchorDiscriminator returns false on short data and validates expected length", () => {
  const expected = Uint8Array.of(1, 2, 3, 4, 5, 6, 7, 8);
  for (let len = 0; len < 8; len++) {
    assert.equal(checkAnchorDiscriminator(expected.slice(0, len), expected), false);
  }
  assert.throws(() => checkAnchorDiscriminator(new Uint8Array(8), new Uint8Array(7)), RangeError);
  assert.throws(() => checkAnchorDiscriminator(new Uint8Array(8), new Uint8Array(9)), RangeError);
  assert.throws(() => checkAnchorDiscriminator([1, 2, 3, 4, 5, 6, 7, 8], expected), TypeError);
});

test("50-case deterministic fuzz roundtrip across u16, u32, u64, and COptionPubkey", () => {
  const nextU32 = makePrng(0x5eed2026);
  for (let i = 0; i < 50; i++) {
    const u16 = nextU32() & 0xffff;
    assert.equal(decodeU16LE(encodeU16LE(u16)), u16);

    const u32 = nextU32();
    assert.equal(decodeU32LE(encodeU32LE(u32)), u32);

    const lo = BigInt(nextU32());
    const hi = BigInt(nextU32());
    const u64 = (hi << 32n) | lo;
    assert.equal(decodeU64LE(encodeU64LE(u64)), u64);

    if (i % 3 === 0) {
      const enc = encodeCOptionPubkey(null);
      assert.equal(enc.length, 36);
      assert.equal(decodeCOptionPubkey(enc), null);
    } else {
      const pk = new Uint8Array(32);
      for (let j = 0; j < 32; j++) {
        pk[j] = nextU32() & 0xff;
      }
      const enc = encodeCOptionPubkey(pk);
      assert.equal(enc.length, 36);
      assert.deepEqual(decodeCOptionPubkey(enc), pk);
    }
  }
});

test("BORSH_THEOREMS manifest matches actual public theorem declarations in Lean sources", () => {
  assert.ok(Array.isArray(BORSH_THEOREMS));
  assert.ok(Object.isFrozen(BORSH_THEOREMS));
  assert.ok(BORSH_THEOREMS.length >= 14, `Expected >= 14 theorems, got ${BORSH_THEOREMS.length}`);

  const fileContents = new Map();
  for (const rel of LEAN_FILES) {
    fileContents.set(rel, stripLeanComments(readFileSync(join(PKG_ROOT, rel), "utf8")));
  }

  const seen = new Set();
  for (const entry of BORSH_THEOREMS) {
    assert.ok(Object.isFrozen(entry));
    assert.ok(!seen.has(entry.qualifiedName), `Duplicate theorem ${entry.qualifiedName}`);
    seen.add(entry.qualifiedName);

    const code = fileContents.get(entry.file);
    assert.ok(code !== undefined, `Unknown Lean source file ${entry.file}`);
    const declRe = new RegExp(`^theorem\\s+${entry.name}\\b`, "m");
    assert.match(code, declRe, `Missing public theorem ${entry.name} in ${entry.file}`);
  }

  // Ensure every public theorem in the Lean files is listed in BORSH_THEOREMS.
  let totalPublicTheorems = 0;
  for (const code of fileContents.values()) {
    const matches = code.match(/^theorem\s+[A-Za-z0-9_']+/gm) ?? [];
    totalPublicTheorems += matches.length;
  }
  assert.equal(BORSH_THEOREMS.length, totalPublicTheorems);
});

test("Lean sources contain zero sorry, zero custom axioms, and zero Mathlib imports", () => {
  const toolchain = readFileSync(join(PKG_ROOT, "lean-toolchain"), "utf8").trim();
  assert.equal(toolchain, "leanprover/lean4:v4.36.0");

  for (const rel of LEAN_FILES) {
    const raw = readFileSync(join(PKG_ROOT, rel), "utf8");
    const code = stripLeanComments(raw);
    assert.doesNotMatch(code, /\bsorry\b/, `Found sorry in ${rel}`);
    assert.doesNotMatch(code, /^\s*axiom\b/m, `Found custom axiom in ${rel}`);
    assert.doesNotMatch(code, /^\s*import\s+Mathlib\b/m, `Found Mathlib import in ${rel}`);
  }
});

test("real lake build exits 0 with zero compiler warnings", () => {
  const elanBin = join(homedir(), ".elan", "bin");
  const lakeBin = process.platform === "win32" ? join(elanBin, "lake.exe") : "lake";
  const env = {
    ...process.env,
    PATH: `${elanBin}${delimiter}${process.env.PATH ?? ""}`,
  };
  const res = spawnSync(lakeBin, ["build"], {
    cwd: PKG_ROOT,
    env,
    encoding: "utf8",
  });

  assert.equal(res.error, undefined, `Failed to spawn lake: ${res.error?.message}`);
  assert.equal(
    res.status,
    0,
    `lake build failed (status ${res.status}):\nSTDOUT:\n${res.stdout}\nSTDERR:\n${res.stderr}`
  );
  const combined = `${res.stdout ?? ""}\n${res.stderr ?? ""}`;
  assert.doesNotMatch(combined, /\bwarning:/i, `lake build emitted warnings:\n${combined}`);
});
