// B5-1 svm-transfer family: offline checks on the shim fixture, its mutants and the Lean files.
// The hub wiring and live proof and mutant tests are in prove.test.mjs; runs are recorded in
// docs/plan/prove-upgrades/NOTES-R6.md.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { discoverCrate } from '../src/discover.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const FIX = path.join(HERE, 'fixtures', 'svm-transfer');
const LIB = path.join(HERE, '..', 'lean', 'ProveLib', 'SvmTransfer.lean');
const MODEL = path.join(HERE, '..', '..', 'svm-model', 'SvmModel', 'Transfer.lean');
const read = (f) => fs.readFileSync(f, 'utf8').replace(/\r\n/g, '\n');
const stripLean = (s) => s.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
const fnBody = (src, name) => src.split(new RegExp(`pub fn ${name}\\(`))[1].split(/\npub fn /)[0];

test('fixture: a zero-dependency crate with no build script or proc macro', () => {
  assert.equal(discoverCrate(FIX).name, 'svm_transfer');
  assert.match(read(path.join(FIX, 'Cargo.toml')), /\[dependencies\]\s*$/);
  assert.equal(fs.existsSync(path.join(FIX, 'build.rs')), false);
  const src = (read(path.join(FIX, 'src', 'lib.rs')) + read(path.join(FIX, 'src', 'mutants.rs'))).replace(/\/\/.*$/gm, '');
  // No derive (Debug would add a core.fmt external), and nothing behind RefCell (Aeneas erases its writes).
  assert.doesNotMatch(src, /#\[derive|RefCell|\bRc\b|\bunsafe\b/);
});

test('fixture: the reference handler checks every guard and writes only after both checked operations', () => {
  const body = fnBody(read(path.join(FIX, 'src', 'lib.rs')), 'transfer_lamports');
  for (const g of ['!from.is_signer', '!from.is_writable || !to.is_writable', 'from.executable || to.executable',
    'from.owner != *program_id', 'from.key == to.key', 'checked_sub(amount)', 'checked_add(amount)']) assert.ok(body.includes(g), g);
  assert.ok(body.indexOf('checked_add') < body.indexOf('from.lamports = new_from'));
});

// Each mutant is the reference with exactly one change; the live run must fail each on a spec clause.
const MUTANTS = {
  no_debit: { drops: 'from.lamports = new_from;' },
  no_signer_check: { drops: '!from.is_signer' },
  self_transfer: { drops: 'from.key == to.key' },
  off_by_one: { adds: 'amount >= from.lamports' },
};

test('mutants: four, each one bug away from the reference', () => {
  const ref = fnBody(read(path.join(FIX, 'src', 'lib.rs')), 'transfer_lamports').replace(/^\s*\/\/.*\n/gm, '');
  const src = read(path.join(FIX, 'src', 'mutants.rs'));
  assert.deepEqual([...src.matchAll(/pub fn (\w+)/g)].map((m) => m[1]), Object.keys(MUTANTS));
  for (const [name, { drops, adds }] of Object.entries(MUTANTS)) {
    const body = fnBody(src, name);
    assert.match(body, /^from: &mut AccountInfo, to: &mut AccountInfo, amount: u64, program_id: &Pubkey\) -> ProgramResult/, name);
    if (drops) {
      assert.ok(ref.includes(drops), `${name}: reference has ${drops}`);
      assert.ok(!body.includes(drops), `${name}: still has ${drops}`);
    }
    if (adds) assert.ok(body.includes(adds) && !ref.includes(adds), name);
    // Every other guard is still there, so the failure belongs to the one change.
    for (const g of ['!from.is_signer', 'from.executable || to.executable', 'from.owner != *program_id', 'from.key == to.key']) {
      if (g !== drops) assert.ok(body.includes(g), `${name}: lost ${g}`);
    }
  }
});

test('Lean: no sorry, admit, axiom or native_decide in the family or the model file', () => {
  for (const f of [LIB, MODEL]) {
    const s = stripLean(read(f));
    assert.doesNotMatch(s, /\bsorry\b|\badmit\b|^\s*(private\s+)?axiom\b|native_decide/m, f);
  }
});

test('Lean: the model adds two guards to debitCreditTransfer and restates none of its guards', () => {
  const s = stripLean(read(MODEL));
  const def = s.split('def transferLamports')[1].split('theorem')[0];
  assert.match(def, /if fromAcct\.pubkey ≠ toAcct\.pubkey ∧ toAcct\.lamports \+ amount ≤ u64Max then\s+debitCreditTransfer fromAcct toAcct callerProgram amount\s+else\s+none/);
  assert.doesNotMatch(def, /isSigner|isWritable|executable|owner/);
  assert.match(s, /def u64Max : Nat := 18446744073709551615\n/);
  assert.equal(2n ** 64n - 1n, 18446744073709551615n);
  // SvmModel.lean imports it, so check-stage's `<Lib>.lean` + `<Lib>/` copy brings it along.
  assert.match(read(path.join(MODEL, '..', '..', 'SvmModel.lean')), /^import SvmModel\.Transfer$/m);
});

test('Lean: the statement macro states every clause, on both result arms', () => {
  const s = read(LIB);
  const macro = s.split('macro "refines_svm_transfer_lamports"')[1].split('syntax')[0];
  const [ok, err] = macro.split('| (.Err _, a\', b\') =>');
  for (const c of ["a'.lamports.val = a.lamports.val - amount.val", "b'.lamports.val = b.lamports.val + amount.val",
    "a'.lamports.val + b'.lamports.val = a.lamports.val + b.lamports.val", "a' = { a with lamports := a'.lamports }",
    "b' = { b with lamports := b'.lamports }", 'SvmModel.Transfer.transferLamports', '= some (']) {
    assert.ok(ok.replace(/\s+/g, ' ').includes(c.replace(/\s+/g, ' ')), c);
  }
  assert.match(err.replace(/\s+/g, ' '), /SvmModel\.Transfer\.transferLamports .* amount\.val = none ∧ a' = a ∧ b' = b ⦄ := \$pf\)/);
  // The tactic names no guard and no `if`, so a mutant fails on the clause it breaks.
  const tactic = s.split('macro_rules')[1];
  assert.doesNotMatch(tactic, /is_signer|is_writable|executable|\.key\b|\.owner\b|split_ifs/);
  assert.match(s, /syntax "prove_svm_transfer" "\[" ident,\* "\]" "\[" ident,\* "\]" : tactic/);
});

test('docs: the trust boundary opens each new file', () => {
  // NOTES-R6.md is private (docs/plan is not mirrored), so the public repo checks the other three.
  const notes = path.join(HERE, '..', '..', '..', 'docs', 'plan', 'prove-upgrades', 'NOTES-R6.md');
  for (const f of [path.join(FIX, 'src', 'lib.rs'), LIB, MODEL, ...(fs.existsSync(notes) ? [notes] : [])]) {
    const head = read(f).split(/\n\s*\n/).slice(0, 2).join('\n');
    assert.match(head, /Rc<RefCell/, f);
    assert.match(head, /shim/, f);
  }
});
