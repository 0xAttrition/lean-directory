// Differential test of the transaction decoder against @solana/web3.js, using results recorded
// in fixtures/web3-corpus.json by scripts/generate-web3-corpus.mjs (web3.js is not a dependency).
// Parser behaviour (did web3 deserialize it?) and Agave sanitisation (is the message valid?) are
// checked separately: web3's deserializer does not sanitise.
import test from "node:test";
import assert from "node:assert/strict";
import fs from "node:fs";
import path from "node:path";
import { fileURLToPath } from "node:url";

import { decodeSolanaTransaction, decodeTxString, encodeBase58, TxDecodeError } from "../src/tx-decoder.mjs";

const CORPUS = JSON.parse(
  fs.readFileSync(path.join(path.dirname(fileURLToPath(import.meta.url)), "fixtures", "web3-corpus.json"), "utf8")
);
const decode = (raw, alts = {}) => decodeSolanaTransaction(decodeTxString(raw, "base64"), { addressLookupTables: alts });
const rejects = (raw, alts) => {
  try {
    decode(raw, alts);
    return false;
  } catch (err) {
    assert.ok(err instanceof TxDecodeError, `unexpected ${err?.constructor?.name}: ${err?.message}`);
    return true;
  }
};

test("corpus covers legacy, v0 and multi-table v0 transactions", () => {
  const versions = CORPUS.valid.map((v) => v.oracle.version);
  assert.ok(versions.includes("legacy") && versions.includes("v0"));
  assert.ok(CORPUS.valid.some((v) => v.oracle.addressTableLookups.length >= 3));
  assert.ok(CORPUS.malformed.length >= 20);
});

test("every valid transaction decodes to exactly the fields web3.js decoded", () => {
  for (const v of CORPUS.valid) {
    const d = decode(v.raw, v.alts);
    const o = v.oracle;
    assert.equal(d.version, o.version, v.name);
    assert.deepEqual(d.signatures, o.signatures, v.name);
    assert.equal(d.signatureCount, o.signatures.length, v.name);
    assert.deepEqual(d.header, o.header, v.name);
    assert.deepEqual(d.staticAccountKeys, o.staticAccountKeys, v.name);
    assert.equal(d.recentBlockhash, o.recentBlockhash, v.name);
    assert.deepEqual(
      d.instructions.map((i) => ({ programIdIndex: i.programIdIndex, accountKeyIndexes: i.accountIndexes, data: encodeBase58(i.data) })),
      o.instructions,
      v.name
    );
    assert.deepEqual(
      d.addressTableLookups.map((l) => ({ accountKey: l.accountKey, writableIndexes: l.writableIndexes, readonlyIndexes: l.readonlyIndexes })),
      o.addressTableLookups,
      v.name
    );
    assert.deepEqual(d.loadedAddresses, o.loadedAddresses, v.name);
    assert.equal(d.altResolved, true, v.name);
    assert.deepEqual(d.accountKeys, [...o.staticAccountKeys, ...o.loadedAddresses.writable, ...o.loadedAddresses.readonly], v.name);
  }
});

test("parser: everything web3.js fails to deserialize is rejected", () => {
  const parseFailures = CORPUS.malformed.filter((m) => !m.web3Parse);
  assert.ok(parseFailures.length > 0);
  for (const m of parseFailures) assert.ok(rejects(m.raw, m.alts), m.name);
  for (const [label, p] of Object.entries(CORPUS.prefixes)) {
    const bytes = Buffer.from(p.raw, "base64");
    for (let len = 0; len < bytes.length; len++) {
      assert.ok(rejects(bytes.subarray(0, len).toString("base64")), `${label} prefix of ${len} bytes accepted`);
    }
    // web3.js reads some strict prefixes without error; the decoder still rejects them (above).
    assert.ok(p.web3ParsedLengths.every((n) => n < bytes.length), label);
  }
});

test("sanitisation: inputs web3.js parses but Agave's sanitiser rejects are rejected", () => {
  const sanitizeOnly = CORPUS.malformed.filter((m) => m.web3Parse && m.agaveSanitize === "reject");
  assert.ok(sanitizeOnly.length >= 10, "parser and sanitiser behaviour differ on a meaningful set");
  for (const m of sanitizeOnly) assert.ok(rejects(m.raw, m.alts), `${m.name} (${m.rule})`);
});

test("stricter than Agave where documented: trailing bytes are rejected", () => {
  const lenient = CORPUS.malformed.filter((m) => m.agaveSanitize === "accept");
  assert.deepEqual(lenient.map((m) => m.name).sort(), ["legacy: trailing byte", "v0: trailing byte"]);
  for (const m of lenient) assert.ok(rejects(m.raw, m.alts), m.name);
});
