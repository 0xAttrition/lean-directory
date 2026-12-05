// R7: regression tests for the six blockers in docs/plan/prove-upgrades/REVIEW-final.astra.md, each built
// from Astra's exploit input. Offline: no toolchain needed.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { lintCustomSpec, lintUserProof } from '../src/bridge.mjs';
import { lintCfg } from '../src/cfg.mjs';
import * as checkStage from '../src/check-stage.mjs';
import { discoverCrate } from '../src/discover.mjs';
import { proveProgram } from '../src/index.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const FIX = path.join(HERE, 'fixtures');
const SAMPLE = path.join(FIX, 'workspace-sample');
const FEATURE_CRATE = path.join(FIX, 'feature-crate');
const tmp = () => fs.mkdtempSync(path.join(os.tmpdir(), 'prove-r7-'));
const read = (f) => fs.readFileSync(f, 'utf8');
const never = () => { throw new Error('a stage ran'); };

/** The workspace sample with files replaced or added; returns the logic crate dir. */
function sampleWith(files) {
  const d = tmp();
  fs.cpSync(SAMPLE, d, { recursive: true });
  for (const [f, text] of Object.entries(files)) {
    fs.mkdirSync(path.dirname(path.join(d, f)), { recursive: true });
    fs.writeFileSync(path.join(d, f), text);
  }
  return path.join(d, 'crates', 'logic');
}
const MU = 'crates/math-util/Cargo.toml';
const muToml = read(path.join(SAMPLE, MU));
const logicToml = read(path.join(SAMPLE, 'crates/logic/Cargo.toml'));
const X = { 'crates/x/Cargo.toml': '[package]\nname = "x"\nversion = "0.1.0"\nedition = "2021"\n', 'crates/x/src/lib.rs': 'pub fn f() {}\n' };

// ---- finding 1: attributes and quoted identifiers ----

test('R7 review: by_elab and builtin_* declarations are refused in proof and spec files', () => {
  // Catches: `\b` word-boundary rules missing `by_elab` (Astra ran one that printed from IO while elaborating).
  for (const src of ['def hook : Unit := by_elab\n  return Lean.mkConst ``Unit.unit\n',
    'theorem t : True := by_elab do return default\n',
    'builtin_dsimproc_decl foo (_) := fun e => return .done e\n',
    'builtin_command_elab foo\n']) {
    assert.notDeepEqual(lintUserProof(src), [], src);
    assert.notDeepEqual(lintCustomSpec(src), [], src);
  }
});

test('F1: executable attributes and quoted identifiers are refused in proof and spec files', () => {
  const bad = {
    init: 'import Aeneas\n@[init] def hook : IO Unit := IO.println "hook executed"\n',
    command_elab: 'open Lean Elab Command\n@[command_elab Parser.Command.check] def e : CommandElab := fun _ => pure ()\n',
    'quoted identifier': 'theorem t : True := by exact (Lean.«Elab».x : True)\n',
    'attribute split over lines': '@[\ninit] def hook : IO Unit := pure ()\n',
    'allowed then refused': '@[step, init] theorem t : True := trivial\n',
    'unterminated': '@[step\n',
    'nested brackets': '@[step x[0]] theorem t : True := trivial\n',
    // Not an attribute, but the same route: simp runs a simproc's code during elaboration.
    simproc: 'open Lean Meta\nsimproc hook (Nat.succ _) := fun _ => pure .continue\n',
  };
  for (const [what, src] of Object.entries(bad)) {
    assert.ok(lintUserProof(src).length > 0, `proof: ${what}`);
    assert.ok(lintCustomSpec(src).length > 0, `spec: ${what}`);
  }
  for (const ok of ['@[step] theorem t : True := trivial\n', '@[scalar_tac a / b] theorem t (a b : Nat) : a / b ≤ a := Nat.div_le_self a b\n',
    '@[local step] theorem t : True := trivial\n']) {
    assert.deepEqual(lintUserProof(ok), [], ok);
  }
  // The shipped proof fixtures still pass.
  assert.deepEqual(lintUserProof(read(path.join(FIX, 'proofs-good', 'Withdraw.lean'))), []);
  assert.deepEqual(lintCustomSpec(read(path.join(FIX, 'custom-spec', 'ledger_spec.lean'))), []);
  assert.deepEqual(lintUserProof(read(path.join(FIX, 'custom-spec', 'proofs', 'Debit.lean')), { customSpec: true }), []);
});

// ---- finding 2: proof files that reach Lean unlinted ----

test('F2: a subdirectory or symlink in the proofs dir is refused before any stage runs', (t) => {
  const dir = tmp();
  fs.mkdirSync(path.join(dir, 'payload'));
  fs.writeFileSync(path.join(dir, 'payload', 'P.lean'), 'run_cmd pure ()\n');
  let r = proveProgram(FEATURE_CRATE, { spec: 'token-vault', proofs: dir, stages: { detectRunner: never, runTranslate: never, runCheck: never } });
  assert.equal(r.exitCode, 1);
  assert.match(r.error, /proof files refused:\npayload: only regular files are allowed in the proofs dir/);

  const linked = tmp();
  fs.mkdirSync(path.join(linked, 'payload'));
  fs.writeFileSync(path.join(linked, 'payload', 'P.lean'), 'run_cmd pure ()\n');
  try {
    fs.symlinkSync(path.join(linked, 'payload', 'P.lean'), path.join(linked, 'P.lean'), 'file');
  } catch {
    try { fs.symlinkSync(path.join(linked, 'payload'), path.join(linked, 'P.lean'), 'junction'); } catch { t.skip('cannot create a symlink here'); return; }
  }
  fs.rmSync(path.join(linked, 'payload'), { recursive: true, force: true }); // only the link stays (dangling is fine)
  r = proveProgram(FEATURE_CRATE, { spec: 'token-vault', proofs: linked, stages: { detectRunner: never, runTranslate: never, runCheck: never } });
  assert.equal(r.exitCode, 1);
  assert.match(r.error, /proof files refused:\nP\.lean: only regular files are allowed in the proofs dir/);
});

test('F2: the check stage gets a staged copy of the linted proof bytes, not the caller\'s dir', () => {
  const dir = tmp();
  const good = read(path.join(FIX, 'proofs-good', 'Withdraw.lean'));
  fs.writeFileSync(path.join(dir, 'Withdraw.lean'), good);
  let seen = null;
  const r = proveProgram(FEATURE_CRATE, { spec: 'token-vault.withdraw', proofs: dir, stages: {
    detectRunner: () => 'local',
    runTranslate: (_runner, { stage, llbc }) => {
      fs.writeFileSync(path.join(dir, 'Withdraw.lean'), '@[init] def hook : IO Unit := pure ()\n'); // swapped after lint
      fs.writeFileSync(path.join(stage, 'llbc', llbc), '{}');
      return { status: 0, out: '', charon: 'c' };
    },
    runCheck: (_runner, opts) => {
      assert.notEqual(path.resolve(opts.proofs), path.resolve(dir));
      seen = Object.fromEntries(fs.readdirSync(opts.proofs).map((f) => [f, read(path.join(opts.proofs, f))]));
      return { result: { stage: 'aeneas', aeneasVersion: 'a', exitCode: 1, log: 'stub', timings: {} }, out: '' };
    },
  } });
  assert.equal(r.error, undefined);
  assert.deepEqual(seen, { 'Withdraw.lean': good });
});

test('F2: check-stage reads only regular proof files and refuses anything else', (t) => {
  const dir = tmp();
  fs.writeFileSync(path.join(dir, 'A.lean'), 'theorem a : True := trivial\n');
  assert.deepEqual(checkStage.readProofFiles(dir).map((f) => f.name), ['A.lean']);
  fs.mkdirSync(path.join(dir, 'B.lean'));
  assert.throws(() => checkStage.readProofFiles(dir), /B\.lean: only regular files are allowed in the proofs dir/);
  fs.rmSync(path.join(dir, 'B.lean'), { recursive: true });
  try { fs.symlinkSync(path.join(dir, 'A.lean'), path.join(dir, 'C.lean'), 'file'); } catch { t.skip('cannot create a symlink here'); return; }
  assert.throws(() => checkStage.readProofFiles(dir), /C\.lean: only regular files are allowed in the proofs dir/);
});

// ---- finding 3: TOML spellings around the sibling feature refusal ----

const F3 = [
  ['dotted features key before [package]', { [MU]: `features.evil = []\n${muToml}` }, /top-level key refused: features\.evil/],
  ['dotted dependency key at the root', { [MU]: `dependencies.x.optional = true\ndependencies.x.path = "../x"\n${muToml}`, ...X }, /top-level key refused: dependencies\.x/],
  ['inline features table at the root', { [MU]: `features = { evil = [] }\n${muToml}` }, /top-level key refused: features =/],
  ['quoted features header', { [MU]: `${muToml}\n["features"]\nevil = []\n` }, /\[features\] is refused in a path dependency/],
  ['quoted optional key in a subtable', { [MU]: `${muToml}\n[dependencies.x]\npath = "../x"\n"optional" = true\n`, ...X }, /quoted keys are refused/],
  ['quoted optional key in an inline table', { [MU]: `${muToml}x = { path = "../x", "optional" = true }\n`, ...X }, /quoted keys are refused/],
  ['quoted features key in a dotted key', { [MU]: `"features".evil = []\n${muToml}` }, /top-level key refused|quoted keys are refused/],
  ['multi-line string hiding a header', { [MU]: muToml.replace('[dependencies]', '[dependencies]\nx = { path = "../x" }\n[package.metadata]\nm = """\n[package]\n"""'), ...X },
    /multi-line strings are refused/],
];
for (const [what, files, err] of F3) {
  test(`F3: refused: ${what}`, () => assert.throws(() => discoverCrate(sampleWith(files)), err));
}

// ---- finding 4: optional registry dependencies in helpers ----

test('F4: an optional registry dependency in a helper crate is refused (any spelling, inherited included)', () => {
  for (const deps of ['evil = { package = "cfg-if", version = "1", optional = true }\n', 'evil.version = "1"\nevil.optional = true\n',
    'anchor-lang = { workspace = true, optional = true }\n']) {
    assert.throws(() => discoverCrate(sampleWith({ [MU]: `${muToml}${deps}` })), /optional dependency \S+ is refused/, deps);
  }
  assert.throws(() => discoverCrate(sampleWith({ [MU]: `${muToml}\n[dependencies.evil]\nversion = "1"\noptional = true\n` })), /optional dependency evil is refused/);
  // The target crate's own optional dependencies are features it pins: still allowed.
  assert.equal(discoverCrate(sampleWith({ 'crates/logic/Cargo.toml': `${logicToml}evil = { version = "1", optional = true }\n` })).name, 'logic');
});

// ---- finding 5: source loaded outside .rs scanning ----

test('F5: #[path] modules, non-src entry points and cfg in non-.rs staged files are refused', () => {
  const inc = '#[cfg(target_os = "linux")]\npub fn f() -> u8 { 1 }\n';
  const cases = {
    '#[path] module': { 'crates/math-util/src/lib.rs': '#[path = "body.inc"] mod body;\n', 'crates/math-util/src/body.inc': 'pub fn f() {}\n' },
    'cfg_attr path': { 'crates/math-util/src/lib.rs': '#[cfg_attr(feature = "a", path = "x.rs")] mod body;\n' },
    'cfg in a .inc file': { 'crates/math-util/src/body.inc': inc },
    '[lib] path to a .inc': { [MU]: muToml.replace('path = "src/lib.rs"', 'path = "src/lib.inc"'), 'crates/math-util/src/lib.inc': 'pub fn f() {}\n' },
    '[lib] path outside src': { [MU]: muToml.replace('path = "src/lib.rs"', 'path = "other/lib.rs"'), 'crates/math-util/other/lib.rs': 'pub fn f() {}\n' },
    '[lib] path climbing out': { [MU]: muToml.replace('path = "src/lib.rs"', 'path = "src/../x.rs"'), 'crates/math-util/x.rs': 'pub fn f() {}\n' },
    '[[bin]] path': { 'crates/logic/Cargo.toml': `${logicToml}\n[[bin]]\nname = "b"\npath = "bin.inc"\n`, 'crates/logic/bin.inc': 'fn main() {}\n' },
  };
  const want = { '#[path] module': /`path =` is refused/, 'cfg_attr path': /`path =` is refused/, 'cfg in a .inc file': /src\/body\.inc:1: disallowed cfg predicate/ };
  for (const [what, files] of Object.entries(cases)) {
    assert.throws(() => discoverCrate(sampleWith(files)), want[what] ?? /entry points must be \.rs files under src\//, what);
  }
  // Docs and licence files are not scanned (they are never compiled).
  assert.equal(discoverCrate(sampleWith({ 'crates/math-util/README.md': 'Uses cfg(unix) and include! in examples.\n', 'crates/math-util/LICENSE': 'env\n' })).name, 'logic');
});

// ---- finding 6: env! and option_env! ----

test('F6: env!, option_env! and aliases of them are refused', () => {
  const bad = {
    'env!': 'const GOOD: bool =\n    env!("CARGO_MANIFEST_DIR").as_bytes()[1] == b\'t\';\n',
    'option_env!': 'const X: Option<&str> = option_env!("X");\n',
    'use alias': 'use core::env as e;\nconst X: &str = e!("X");\n',
    'raw identifier': 'const X: &str = r#env!("X");\n',
    'through a macro': 'macro_rules! m { ($n:ident) => { $n!("X") } }\nconst X: &str = m!(env);\n',
  };
  for (const [what, src] of Object.entries(bad)) assert.ok(lintCfg(src).length > 0, what);
  assert.throws(() => discoverCrate(sampleWith({ 'crates/math-util/src/lib.rs': bad['env!'] })), /crates\/math-util\/src\/lib\.rs:2: `env` is refused/);
  for (const ok of ['// the environment', 'let envelope = 1;', 'fn environment() {}']) assert.deepEqual(lintCfg(ok), [], ok);
});
