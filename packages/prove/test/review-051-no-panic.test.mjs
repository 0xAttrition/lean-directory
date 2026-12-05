// REVIEW-051: failing tests for the no-panic / author auto-proof / scaffold change.
// Offline tests run everywhere; the live test needs LEANSVM_PROVE_LIVE=1 (WSL, local runner).
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { NO_PANIC_CLAIM, TRUSTED, buildReceipt, proveProgram } from '../src/index.mjs';

const LIVE = process.env.LEANSVM_PROVE_LIVE === '1';
const tmp = () => fs.mkdtempSync(path.join(os.tmpdir(), 'review-051-'));

const noPanicReceipt = () => buildReceipt({ crate: { name: 'sample', root: '/x', crates: [] }, sourceSha256: 'a', features: [], defaultFeatures: true,
  obligations: [{ slug: 'no-panic', function: 'm::cap' }], translate: { status: 0 }, runner: 'local',
  check: { stage: 'lean', lakeBuildExitCode: 0, sorryCount: 0, customAxiomCount: 0, axioms: [], kernelReplay: { ok: true },
    obligations: [{ function: 'm::cap', theorem: 'ProveBridge.m_cap_refines', status: 'proven' }] } });

// F1. Aeneas Std models `Vec::with_capacity` as total (`-canFail`, returns Vec.new) and `vec![x; n]` / Vec.push as
// failing only past usize::MAX elements. Real Rust panics with "capacity overflow" once n * size_of::<T>() > isize::MAX,
// and on Solana any allocation past the 32 KiB heap aborts the program. A no-panic receipt must not claim "no panic"
// for that unqualified: either the trusted list names the allocation model, or the claim says allocation is not covered.
test('review-051 F1: a no-panic receipt states that allocation failure (capacity overflow, heap exhaustion) is not modelled', () => {
  const r = noPanicReceipt();
  const text = [...r.proven, ...r.trusted].join('\n');
  assert.match(text, /alloc|heap|capacity/i, `nothing in proven/trusted says allocation is outside the model:\n${text}`);
});

// F2. "no ... arithmetic overflow" reads as "never overflows". Aeneas treats `as` casts as truncation (UScalar.cast is
// zeroExtend/truncate) and wrapping_* / overflowing_* as total, so `fn f(x: u64) -> u8 { x as u8 }` is "proven" with
// this sentence. Only overflow that panics (checked +, -, *, /, %, shifts in Rust's debug semantics) is excluded.
test('review-051 F2: the no-panic claim limits "overflow" to overflow that panics', () => {
  assert.doesNotMatch(NO_PANIC_CLAIM, /no panic, arithmetic overflow,/, 'unqualified "arithmetic overflow" also covers `as` truncation and wrapping_* ops, which the proof allows');
});

// F3. Divergence: the claim says "no divergence", but the model has no compute budget or stack bound; a function that
// returns after 2^64 iterations, or recurses deeply, is "proven" and still fails on Solana (compute units, call depth 64).
test('review-051 F3: the no-panic receipt says compute budget and stack depth are outside the model', () => {
  const r = noPanicReceipt();
  const text = [...r.proven, ...r.trusted].join('\n');
  assert.match(text, /compute|stack/i, `nothing says compute budget / call depth are outside the model:\n${text}`);
});

// F1 live evidence: a crate whose function panics in Rust for large n gets ok:true today.
test('review-051 F1 live: Vec::with_capacity(n) is not proven no-panic', { skip: !LIVE && 'needs LEANSVM_PROVE_LIVE=1', timeout: 3_600_000 }, () => {
  const d = tmp();
  fs.mkdirSync(path.join(d, 'src'));
  fs.writeFileSync(path.join(d, 'Cargo.toml'), '[package]\nname = "cap_sample"\nversion = "0.0.0"\nedition = "2021"\n\n[lib]\ncrate-type = ["lib"]\n');
  // Rust: with_capacity panics "capacity overflow" when n * 8 > isize::MAX (any n > 2^60 on 64-bit).
  fs.writeFileSync(path.join(d, 'src', 'lib.rs'), 'pub mod m {\n    pub fn cap(n: usize) -> Vec<u64> {\n        Vec::with_capacity(n)\n    }\n\n    pub fn trunc(x: u64) -> u8 {\n        x as u8\n    }\n}\n');
  const r = proveProgram(d, { spec: 'no-panic=m::cap,no-panic=m::trunc' });
  console.log(JSON.stringify({ error: r.error, ok: r.receipt?.ok, obligations: r.receipt?.obligations.map((o) => [o.function, o.status, o.reason?.slice(0, 600)]), proven: r.receipt?.proven }));
  assert.equal(r.error, undefined, r.error);
  const cap = r.receipt.obligations.find((o) => o.function === 'm::cap');
  // Desired: either refused/failed, or proven with a receipt that does not say "no panic" without the allocation caveat.
  if (cap.status === 'proven') {
    assert.match([...r.receipt.proven, ...r.receipt.trusted].join('\n'), /alloc|heap|capacity/i, 'm::cap (panics for n > 2^60) proven "no panic" with no allocation caveat');
  }
});

// F4. Hygiene of the offline contract: TRUSTED[0] says "Aeneas Std scalar library", but no-panic proofs also rest on
// Aeneas Std's Vec, Slice, Option and Result models. Kept as a sub-check of F1 (same fix).
test('review-051 F4: the trusted Aeneas line is not limited to the scalar library for no-panic', () => {
  const r = noPanicReceipt();
  assert.ok(!r.trusted.includes(TRUSTED[0]) || !/scalar library$/.test(TRUSTED[0]), 'no-panic relies on Aeneas Std Vec/Slice models too, not only scalars');
});

// F5 (nit). scaffold checks existsSync, then writeFileSync: a dangling symlink at the output path passes the check and
// the write follows it, creating a file elsewhere. `fs.writeFileSync(file, text, { flag: 'wx' })` refuses both.
test('review-051 F5: scaffold does not write through a dangling symlink at --out', async () => {
  const { scaffold } = await import('../src/scaffold.mjs');
  const d = tmp();
  const target = path.join(d, 'elsewhere.lean');
  const out = path.join(d, 'claim_spec.lean');
  try { fs.symlinkSync(target, out, 'file'); } catch (e) { return test.skip?.(`cannot create symlinks here: ${e.code}`); }
  const example = path.join(path.dirname(new URL(import.meta.url).pathname.replace(/^\/([A-Za-z]:)/, '$1')), '..', '..', '..', 'docs', 'examples', 'escrow-claim', 'crate');
  try { scaffold(example, 'escrow::claim', { out }); } catch { /* refusing is the fix */ }
  assert.equal(fs.existsSync(target), false, 'scaffold followed a dangling symlink and wrote outside --out');
});

