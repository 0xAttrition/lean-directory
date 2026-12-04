#!/usr/bin/env node
/**
 * Regenerates test/fixtures/web3-corpus.json, the oracle for test/differential-web3.test.mjs.
 *
 * @solana/web3.js is NOT a dependency of this package. Install it in a scratch directory outside
 * the repo and pass that directory:
 *
 *   mkdir /tmp/web3oracle && cd /tmp/web3oracle && npm init -y && npm install --ignore-scripts @solana/web3.js@1
 *   node packages/agent-guard/scripts/generate-web3-corpus.mjs /tmp/web3oracle
 *
 * Output is deterministic (fixed seeds and blockhash; ed25519 signatures are deterministic).
 *
 * What is recorded:
 * - valid: legacy, v0 and multi-lookup-table transactions built and signed with web3.js, then
 *   read back with VersionedTransaction.deserialize; the fields web3 decoded are the oracle.
 * - malformed: byte-level mutations of a valid legacy and v0 transaction. `web3Parse` records
 *   whether web3's deserializer accepted them (parser behaviour only). `agaveSanitize` is the
 *   separate, hand-labelled verdict of Agave's message sanitisation and account-lock rules
 *   (legacy.rs / v0 sanitize, transaction/sanitized.rs), with the rule named in `rule`. web3's
 *   parser does not sanitise, so these two columns can differ.
 * - prefixes: for every strict prefix of two valid transactions, whether web3 parsed it.
 */
import fs from "node:fs";
import path from "node:path";
import { createRequire } from "node:module";
import { fileURLToPath } from "node:url";

const oracleDir = process.argv[2];
if (!oracleDir) {
  process.stderr.write("usage: generate-web3-corpus.mjs <dir containing node_modules/@solana/web3.js>\n");
  process.exit(2);
}
const require = createRequire(path.join(path.resolve(oracleDir), "package.json"));
const web3 = require("@solana/web3.js");
const bs58 = require("bs58");
const enc58 = (b) => (bs58.default ?? bs58).encode(Buffer.from(b));
const {
  Keypair, PublicKey, SystemProgram, ComputeBudgetProgram, Transaction, TransactionInstruction,
  TransactionMessage, VersionedTransaction, AddressLookupTableAccount,
} = web3;

const kp = (i) => Keypair.fromSeed(Uint8Array.from({ length: 32 }, (_, j) => (i * 13 + j) & 0xff));
const pk = (i) => kp(i).publicKey;
const BLOCKHASH = enc58(Uint8Array.from({ length: 32 }, (_, j) => (j * 7 + 3) & 0xff));
const PROGRAM = pk(200);
const payer = kp(1);
const second = kp(2);

function alt(tableIndex, firstKey, count) {
  return new AddressLookupTableAccount({
    key: pk(tableIndex),
    state: {
      deactivationSlot: BigInt("18446744073709551615"),
      lastExtendedSlot: 0,
      lastExtendedSlotStartIndex: 0,
      authority: undefined,
      addresses: Array.from({ length: count }, (_, i) => pk(firstKey + i)),
    },
  });
}

const custom = (keys, data) =>
  new TransactionInstruction({ programId: PROGRAM, keys: keys.map(([pubkey, isSigner, isWritable]) => ({ pubkey, isSigner, isWritable })), data: Buffer.from(data) });

function legacy(name, ixs, signers = [payer], nonceInfo) {
  const tx = new Transaction({ feePayer: payer.publicKey, ...(nonceInfo ? { nonceInfo, minContextSlot: 0 } : { blockhash: BLOCKHASH, lastValidBlockHeight: 0 }) });
  if (nonceInfo) tx.recentBlockhash = nonceInfo.nonce;
  tx.add(...ixs);
  tx.sign(...signers);
  return { name, bytes: tx.serialize(), alts: [] };
}

function v0(name, ixs, alts, signers = [payer]) {
  const msg = new TransactionMessage({ payerKey: payer.publicKey, recentBlockhash: BLOCKHASH, instructions: ixs }).compileToV0Message(alts);
  const tx = new VersionedTransaction(msg);
  tx.sign(signers);
  return { name, bytes: tx.serialize(), alts };
}

const T1 = alt(100, 10, 20);
const T2 = alt(101, 40, 30);
const T3 = alt(102, 80, 8);

const valid = [
  legacy("legacy transfer", [SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: pk(3), lamports: 5000 })]),
  legacy(
    "legacy durable nonce",
    [SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: pk(3), lamports: 1 })],
    [payer],
    { nonce: BLOCKHASH, nonceInstruction: SystemProgram.nonceAdvance({ noncePubkey: pk(4), authorizedPubkey: payer.publicKey }) }
  ),
  legacy("legacy create account, custom program, compute budget", [
    ComputeBudgetProgram.setComputeUnitPrice({ microLamports: 1000 }),
    SystemProgram.createAccount({ fromPubkey: payer.publicKey, newAccountPubkey: second.publicKey, lamports: 2039280, space: 165, programId: PROGRAM }),
    custom([[second.publicKey, false, true], [pk(5), false, false], [payer.publicKey, true, false]], [1, 2, 3, 4]),
  ], [payer, second]),
  legacy("legacy two signers", [SystemProgram.transfer({ fromPubkey: second.publicKey, toPubkey: pk(6), lamports: 7 })], [payer, second]),
  legacy("legacy ten instructions", Array.from({ length: 10 }, (_, i) => SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: pk(20 + i), lamports: i + 1 }))),
  legacy("legacy 200-byte instruction data (two-byte compact-u16)", [custom([[payer.publicKey, true, true]], Array.from({ length: 200 }, (_, i) => i & 0xff))]),
  v0("v0 without lookup tables", [SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: pk(3), lamports: 9 })], []),
  v0("v0 one lookup table", [
    SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: pk(12), lamports: 9 }),
    custom([[pk(15), false, false], [pk(16), false, true], [pk(3), false, false]], [7]),
  ], [T1]),
  v0("v0 three lookup tables", [
    ComputeBudgetProgram.setComputeUnitLimit({ units: 200000 }),
    SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: pk(11), lamports: 1 }),
    SystemProgram.transfer({ fromPubkey: payer.publicKey, toPubkey: pk(45), lamports: 2 }),
    custom([[pk(82), false, true], [pk(50), false, false], [pk(13), false, false], [pk(87), false, false]], [9, 9]),
  ], [T1, T2, T3]),
  v0("v0 two lookup tables, two signers", [
    SystemProgram.transfer({ fromPubkey: second.publicKey, toPubkey: pk(41), lamports: 3 }),
    custom([[pk(18), false, false], [second.publicKey, true, false]], []),
  ], [T1, T2], [payer, second]),
];

function oracle(bytes, alts) {
  const tx = VersionedTransaction.deserialize(bytes);
  const m = tx.message;
  const loaded = alts.length ? m.getAccountKeys({ addressLookupTableAccounts: alts }).accountKeysFromLookups : { writable: [], readonly: [] };
  return {
    version: m.version === "legacy" ? "legacy" : "v0",
    signatures: tx.signatures.map(enc58),
    header: m.header,
    staticAccountKeys: m.staticAccountKeys.map((k) => k.toBase58()),
    recentBlockhash: m.recentBlockhash,
    instructions: m.compiledInstructions.map((i) => ({ programIdIndex: i.programIdIndex, accountKeyIndexes: i.accountKeyIndexes, data: enc58(i.data) })),
    addressTableLookups: (m.addressTableLookups ?? []).map((l) => ({ accountKey: l.accountKey.toBase58(), writableIndexes: l.writableIndexes, readonlyIndexes: l.readonlyIndexes })),
    loadedAddresses: { writable: loaded.writable.map((k) => k.toBase58()), readonly: loaded.readonly.map((k) => k.toBase58()) },
  };
}

const altMap = (alts) => Object.fromEntries(alts.map((a) => [a.key.toBase58(), a.state.addresses.map((k) => k.toBase58())]));
const web3Parses = (bytes) => {
  try {
    VersionedTransaction.deserialize(bytes);
    return true;
  } catch {
    return false;
  }
};

// Byte offsets inside a transaction with < 128 signatures and < 128 static keys.
function layout(bytes) {
  const n = bytes[0];
  const msg = 1 + 64 * n;
  const prefix = bytes[msg] & 0x80 ? 1 : 0;
  const header = msg + prefix;
  const keyCount = bytes[header + 3];
  const keys = header + 4;
  const firstIx = keys + 32 * keyCount + 32 + 1;
  return { n, msg, header, keyCount, keys, firstIx };
}

const splice = (bytes, at, del, ins = []) => Uint8Array.from([...bytes.slice(0, at), ...ins, ...bytes.slice(at + del)]);
const setByte = (bytes, at, v) => splice(bytes, at, 1, [v]);

const base = { legacy: valid[2], v0: valid[8] };
const malformed = [];
for (const [label, src] of Object.entries(base)) {
  const b = src.bytes;
  const L = layout(b);
  const add = (name, bytes, agaveSanitize, rule) => malformed.push({ name: `${label}: ${name}`, raw: Buffer.from(bytes).toString("base64"), alts: altMap(src.alts), web3Parse: web3Parses(bytes), agaveSanitize, rule });
  add("trailing byte", [...b, 0], "accept", "Agave's RPC decoder allows trailing bytes; agent-guard rejects them (stricter, fail closed)");
  add("truncated by one byte", b.slice(0, -1), "reject", "short read");
  add("signature count one too many", splice(b, 0, 1, [L.n + 1, ...new Array(64).fill(0)]), "reject", "signature count must equal num_required_signatures");
  add("non-canonical compact-u16 signature count", splice(b, 0, 1, [L.n | 0x80, 0x00]), "reject", "short_vec rejects alias encodings");
  add("no writable fee payer", setByte(b, L.header + 1, b[L.header]), "reject", "num_readonly_signed_accounts < num_required_signatures");
  add("readonly unsigned overflow", setByte(b, L.header + 2, 250), "reject", "header counts exceed static keys");
  add("program id index out of range", setByte(b, L.firstIx, 250), "reject", "program_id_index < static key count");
  add("program id is the fee payer", setByte(b, L.firstIx, 0), "reject", "program_id_index must not be 0 (payer)");
  add("duplicate static key", splice(b, L.keys + 32, 32, b.slice(L.keys, L.keys + 32)), "reject", "account keys must be unique (account locks)");
  if (label === "v0") {
    add("message version 1 prefix", setByte(b, L.msg, 0x81), "reject", "only legacy and v0 messages");
    // The last byte is the last table's final readonly index (table 3 has one readonly entry).
    add("lookup readonly index beyond its table", setByte(b, b.length - 1, 200), "reject", "lookup indexes must be inside the supplied table");
  }
}
{
  // Legacy transfer: its only instruction has two accounts, so firstIx + 2 is an account index.
  const b = valid[0].bytes;
  const bad = setByte(b, layout(b).firstIx + 2, 250);
  malformed.push({ name: "legacy: instruction account index out of range", raw: Buffer.from(bad).toString("base64"), alts: {}, web3Parse: web3Parses(bad), agaveSanitize: "reject", rule: "instruction account indexes < total keys" });
}

const prefixes = Object.fromEntries(
  Object.entries(base).map(([label, src]) => [label, { raw: Buffer.from(src.bytes).toString("base64"), web3ParsedLengths: Array.from({ length: src.bytes.length }, (_, i) => i).filter((i) => web3Parses(src.bytes.slice(0, i))) }])
);

const corpus = {
  about: "Oracle corpus recorded with @solana/web3.js " + require("@solana/web3.js/package.json").version + ". Regenerate with generate-web3-corpus.mjs (see its header). Not an npm dependency of this package.",
  valid: valid.map((v) => ({ name: v.name, raw: Buffer.from(v.bytes).toString("base64"), alts: altMap(v.alts), oracle: oracle(v.bytes, v.alts) })),
  malformed,
  prefixes,
};
const out = path.join(path.dirname(fileURLToPath(import.meta.url)), "..", "test", "fixtures", "web3-corpus.json");
fs.writeFileSync(out, JSON.stringify(corpus, null, 1) + "\n");
process.stdout.write(`wrote ${out}: ${corpus.valid.length} valid, ${malformed.length} malformed, ${Object.keys(prefixes).length} prefix sets\n`);
