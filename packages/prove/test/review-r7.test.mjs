// R8: regression tests for docs/plan/prove-upgrades/REVIEW-r7.md (N1 to N9 and the false refusals), each built
// from the review's exact input. Offline: no toolchain needed.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { lintCustomSpec, lintUserProof } from '../src/bridge.mjs';
import { lintCfg } from '../src/cfg.mjs';
import { discoverCrate, stageCrate } from '../src/discover.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const FIX = path.join(HERE, 'fixtures');
const SAMPLE = path.join(FIX, 'workspace-sample');
const tmp = () => fs.mkdtempSync(path.join(os.tmpdir(), 'prove-r8-'));
const read = (f) => fs.readFileSync(f, 'utf8');

/** The workspace sample under `<tmp>/<sub>` with files replaced or added; returns the logic crate dir. */
function sampleWith(files, { into } = {}) {
  const d = into ?? tmp();
  fs.cpSync(SAMPLE, d, { recursive: true });
  for (const [f, text] of Object.entries(files)) {
    fs.mkdirSync(path.dirname(path.join(d, f)), { recursive: true });
    fs.writeFileSync(path.join(d, f), text);
  }
  return path.join(d, 'crates', 'logic');
}
const MU = 'crates/math-util/Cargo.toml';
const MU_LIB = 'crates/math-util/src/lib.rs';
const muToml = read(path.join(SAMPLE, MU));
const rootToml = read(path.join(SAMPLE, 'Cargo.toml'));
const refusedBoth = (src, what = src) => {
  assert.notDeepEqual(lintUserProof(src), [], `proof: ${what}`);
  assert.notDeepEqual(lintCustomSpec(src), [], `spec: ${what}`);
};

// ---- N1: commands that run code while the module elaborates ----

test('N1: #guard, decide +native and Lean.reduceBool are refused in proof and spec files', () => {
  refusedBoth('import Aeneas\n#guard (match (IO.FS.writeFile "gen/Expected.lean" "x" : IO Unit).run () with | .ok _ _ => true | .error _ _ => false)\n', 'L1 #guard');
  refusedBoth('example : (match (IO.FS.writeFile "x" "y" : IO Unit).run () with | _ => true) = true := by decide +native\n', 'L2 decide +native');
  refusedBoth('theorem t : Lean.reduceBool true = true := Lean.ofReduceBool _ _ rfl\n', 'L3 reduceBool');
  // Each rule on its own, without the IO term that the IO rule would also catch.
  for (const src of ['#guard 1 + 1 == 2\n', '#check Nat\n', '#guard_msgs in\nexample : True := trivial\n', 'example : 2 + 2 = 4 := by decide +native\n',
    'example : 2 + 2 = 4 := by native_decide\n', 'theorem t : reduceNat 1 = 1 := rfl\n', 'def x : Nat := unsafeBaseIO (pure 1)\n',
    'def f : BaseIO Unit := pure ()\n', 'def f : EIO String Unit := pure ()\n', 'open IO in\nexample : True := trivial\n']) refusedBoth(src);
});

test('N7: open ... in split by a comment is refused', () => {
  refusedBoth('open Lean -- x\nin\ntheorem t : True := trivial\n');
  refusedBoth('open Lean /- x -/\nin\ntheorem t : True := trivial\n');
  refusedBoth('open Lean /- a /- nested -/ b: c -/\nin\ntheorem t : True := trivial\n');
  assert.deepEqual(lintUserProof('open Lean\n-- used in t\ntheorem t : True := trivial\n'), [], 'in inside a comment is not an in');
  // A backtracking regex took minutes on this; the scan is linear.
  const t0 = Date.now();
  lintUserProof(`open A ${'/- -/ '.repeat(5000)}:`);
  assert.ok(Date.now() - t0 < 2000, 'open scan is not linear');
  // The scan stops (and refuses) after 4000 characters of names, so many `open` lines cannot make it quadratic.
  refusedBoth(`open A\n${'B '.repeat(3000)}\n`, 'long open');
});

test('N8: binder_predicate is refused', () => {
  refusedBoth('binder_predicate x " >>> " y:term => `($x > $y)\n');
});

test('N9: sorryAx is refused in spec files', () => {
  assert.notDeepEqual(lintCustomSpec('def spec : Prop := sorryAx Prop false\n'), []);
});

test('@[simp] and @[local simp] helper lemmas pass; @[init] is still refused', () => {
  assert.deepEqual(lintUserProof("@[simp] theorem add_zero' (n : Nat) : n + 0 = n := rfl\n"), []);
  assert.deepEqual(lintUserProof("@[local simp] theorem add_zero' (n : Nat) : n + 0 = n := rfl\n"), []);
  assert.deepEqual(lintCustomSpec("@[simp] theorem add_zero' (n : Nat) : n + 0 = n := rfl\n"), []);
  refusedBoth('@[simp, init] def hook : Unit := ()\n');
  refusedBoth('@[simproc] def hook : Unit := ()\n');
});

// ---- N2: [target] parent table with dotted keys ----

test('N2: a [target] table with dotted keys is refused like [target.x.dependencies]', () => {
  const evil = '#[cfg(feature = "evil")]\npub fn f() -> u8 { 0 }\n#[cfg(not(feature = "evil"))]\npub fn f() -> u8 { 1 }\n';
  assert.throws(() => discoverCrate(sampleWith({ [MU]: `${muToml}\n[target]\nbpfel-unknown-none.dependencies.evil = { package = "cfg-if", version = "1", optional = true }\n`, [MU_LIB]: evil })),
    /\[target\] is refused: target-specific tables/, 'C1');
  assert.throws(() => discoverCrate(sampleWith({ [MU]: `${muToml}\n[target]\nx86_64-unknown-linux-gnu.dependencies.x = { path = "../x" }\n`,
    'crates/x/Cargo.toml': '[package]\nname = "x"\nversion = "0.1.0"\n', 'crates/x/src/lib.rs': '#[cfg(target_os = "linux")]\npub fn f() {}\n' })), /\[target\] is refused/, 'C2');
  assert.throws(() => discoverCrate(sampleWith({ 'crates/logic/Cargo.toml': `${read(path.join(SAMPLE, 'crates/logic/Cargo.toml'))}\n[target]\n"cfg(unix)".dependencies.y = "1"\n` })),
    /\[target\] is refused/, 'target crate');
});

// ---- N3: compile-time inputs from outside the staged tree ----

test('N3: include_bytes!/include_str! outside the crate and file!() are refused', () => {
  const bad = {
    R1: 'const GOOD: bool = include_bytes!("/etc/os-release")[5] == b\'U\';\n',
    R2: 'const N: &str = include_str!("../../../../obligations.json");\n',
    R3: 'const GOOD: bool = file!().as_bytes()[0] != b\'/\';\n',
    'windows absolute': 'const N: &str = include_str!("C:/x.txt");\n',
    'non-literal path': 'const N: &str = include_str!(concat!("/etc", "/os-release"));\n',
    'use alias': 'use core::include_bytes as ib;\nconst N: &[u8] = ib!("/etc/os-release");\n',
    'file! after a comment': 'const F: &str = file /* x */ !();\n',
  };
  for (const [what, src] of Object.entries(bad)) {
    assert.notDeepEqual(lintCfg(src), [], what);
    assert.throws(() => discoverCrate(sampleWith({ [MU_LIB]: src })), /refused/, what);
  }
  // Climbing out of the crate but staying inside the workspace is still out of the crate.
  assert.throws(() => discoverCrate(sampleWith({ [MU_LIB]: 'const N: &str = include_str!("../../logic/src/lib.rs");\n' })), /climbs out of the crate/);
  assert.throws(() => discoverCrate(sampleWith({ [MU_LIB]: 'const N: &str = include_str!("missing.txt");\n' })), /not a staged file/);
  assert.deepEqual(lintCfg('const M: &str = module_path!();\nconst L: u32 = line!();\n'), [], 'R5 control');
});

test('N3: include_str! of a file inside the crate passes and the staged copy holds that file', () => {
  const dir = sampleWith({ [MU_LIB]: '#![doc = include_str!("../README.md")]\nconst T: &[u8] = include_bytes!("table.bin");\npub fn f() -> u8 { T[0] }\n',
    'crates/math-util/README.md': '# math-util\n', 'crates/math-util/src/table.bin': '\x07' });
  const crate = discoverCrate(dir);
  const dest = tmp();
  stageCrate(crate, dest);
  assert.equal(read(path.join(dest, 'crates/math-util/src/table.bin')), '\x07');
  assert.equal(read(path.join(dest, 'crates/math-util/README.md')), '# math-util\n');
});

test('N3: include_str! out of the crate inside a #[cfg(test)] module passes; the same outside it stays refused', () => {
  // packages/share-math/rust-core reads ../../test/vectors.txt in its tests: compiled in neither build.
  const testMod = '#[cfg(test)]\nmod tests {\n    #[test]\n    fn v() { let s = include_str!("../../test/vectors.txt"); let _ = env!("CARGO_MANIFEST_DIR"); assert!(!s.is_empty()); }\n}\n';
  assert.deepEqual(lintCfg(`pub fn f() -> u8 { 1 }\n${testMod}`), []);
  assert.notDeepEqual(lintCfg(`pub fn f() -> &'static str { include_str!("../../test/vectors.txt") }\n${testMod}`), []);
  // Lexer tricks that would stretch the test module over later code fall back to "not test".
  for (const trick of ['#[cfg(test)]\nmod t { const S: &str = "{"; }\nconst N: &str = include_str!("/etc/os-release");\n',
    "#[cfg(test)]\nmod t { const S: char = '{'; }\nconst N: &str = include_str!(\"/etc/os-release\");\n",
    '#[cfg(test)]\nmod t { /* { */ }\nconst N: &str = include_str!("/etc/os-release");\n',
    '#[cfg(test)]\nmod t { const S: &str = r#"{"#; }\nconst N: &str = include_str!("/etc/os-release");\n',
    '#[cfg(test)]\nmod t { const S: &str = "\\"{"; }\nconst N: &str = include_str!("/etc/os-release");\n',
    '#[cfg(not(test))]\nmod t {\nconst N: &str = include_str!("/etc/os-release");\n}\n',
    // A macro can paste its input outside the module: only a file-level #[cfg(test)] mod counts.
    'macro_rules! m { (#[cfg(test)] mod t { $e:expr }) => { pub const N: &str = $e; } }\nm!(#[cfg(test)] mod t { include_str!("/etc/os-release") });\n',
    'm! { #[cfg(test)] mod t { const N: &str = include_str!("/etc/os-release"); } }\n',
    // Unbalanced braces mean the lexer and rustc may disagree: nothing counts as test-only.
    '#[cfg(test)]\nmod t { const N: &str = include_str!("/etc/os-release"); }\nfn g() {\n']) {
    assert.notDeepEqual(lintCfg(trick), [], trick);
  }
});

// ---- N4: cargo config and toolchain files around the build ----

test('N4: .cargo/config.toml and rust-toolchain(.toml) above or inside the workspace are refused, with the reason', () => {
  const parent = tmp();
  fs.mkdirSync(path.join(parent, '.cargo'));
  fs.writeFileSync(path.join(parent, '.cargo', 'config.toml'), '[target.sbf-solana-solana]\nrustflags = ["--cfg", \'feature="evil"\']\n');
  const logic = sampleWith({}, { into: path.join(parent, 'ws') });
  assert.throws(() => discoverCrate(logic), /\.cargo[\\/]config\.toml is refused: Cargo reads \.cargo\/config files from the build directory and every parent directory/, 'C6 config');
  fs.rmSync(path.join(parent, '.cargo'), { recursive: true });
  fs.writeFileSync(path.join(parent, 'rust-toolchain.toml'), '[toolchain]\nchannel = "1.70"\n');
  assert.throws(() => discoverCrate(logic), /rust-toolchain\.toml is refused/, 'C6 toolchain');
  fs.rmSync(path.join(parent, 'rust-toolchain.toml'));
  fs.writeFileSync(path.join(parent, '.cargo-not-config'), '');
  assert.equal(discoverCrate(logic).name, 'logic', 'control: nothing above');
  // Inside the workspace but in a crate that is not staged (the program crate a deploy builds from).
  for (const f of ['programs/anchor/.cargo/config.toml', 'programs/anchor/.cargo/config', 'programs/rust-toolchain']) {
    assert.throws(() => discoverCrate(sampleWith({ [f]: '[build]\nrustflags = ["--cfg", "unix"]\n' })), /is refused/, f);
  }
  // A standalone crate: its ancestors are checked too.
  const solo = tmp();
  fs.cpSync(path.join(FIX, 'svm-transfer'), path.join(solo, 'a', 'crate'), { recursive: true });
  fs.writeFileSync(path.join(solo, 'rust-toolchain'), 'nightly\n');
  assert.throws(() => discoverCrate(path.join(solo, 'a', 'crate')), /rust-toolchain is refused/);
});

// ---- N5: lint the bytes that are staged ----

test('N5: a source swapped between discoverCrate and stageCrate is not staged', () => {
  const dir = sampleWith({});
  const crate = discoverCrate(dir);
  const linted = read(path.join(crate.base, MU_LIB));
  fs.writeFileSync(path.join(crate.base, MU_LIB), '#[cfg(target_os = "linux")]\npub fn f() -> u8 { 1 }\n#[cfg(not(target_os = "linux"))]\npub fn f() -> u8 { 0 }\n');
  const dest = tmp();
  stageCrate(crate, dest);
  assert.equal(read(path.join(dest, MU_LIB)), linted);
});

// ---- N6: build profiles and unstable Cargo features ----

test('N6: [profile] settings that change compiled code and cargo-features are refused; a safe release profile passes', () => {
  const bad = {
    C4: rootToml.replace('overflow-checks = true', 'overflow-checks = false\ndebug-assertions = false'),
    C5: `cargo-features = ["profile-rustflags"]\n${rootToml}rustflags = ["--cfg", 'feature="evil"']\n`,
    'cargo-features alone': `cargo-features = ["edition2024"]\n${rootToml}`,
    'dotted under [profile]': `${rootToml}\n[profile]\nrelease.overflow-checks = false\n`,
    'inline table under [profile]': `${rootToml}\n[profile]\nrelease = { overflow-checks = false }\n`,
    'package override': `${rootToml}\n[profile.release.package.math-util]\noverflow-checks = false\n`,
    'dev profile': `${rootToml}\n[profile.dev]\noverflow-checks = false\n`,
    'panic strategy': `${rootToml}panic = "unwind"\n`,
  };
  for (const [what, text] of Object.entries(bad)) assert.throws(() => discoverCrate(sampleWith({ 'Cargo.toml': text })), /cargo-features is refused|\[profile[^\]]*\] .* is refused/, what);
  assert.throws(() => discoverCrate(sampleWith({ [MU]: `${muToml}\n[profile.release]\ndebug-assertions = false\n` })), /\[profile\.release\] .* is refused/, 'member manifest');
  const ok = `${rootToml}lto = "fat"\ncodegen-units = 1\nopt-level = 3\ndebug-assertions = true\n\n[profile.release.build-override]\nopt-level = 3\nincremental = false\ncodegen-units = 1\n`;
  assert.equal(discoverCrate(sampleWith({ 'Cargo.toml': ok })).name, 'logic');
});

// ---- false refusals: ordinary input passes, the hostile twin stays refused ----

test('false refusals: shebangs and env: in scripts and YAML pass; env! in Rust stays refused', () => {
  assert.equal(discoverCrate(sampleWith({ 'crates/math-util/scripts/check.sh': '#!/usr/bin/env bash\ncargo test\n' })).name, 'logic', 'X4');
  assert.equal(discoverCrate(sampleWith({ 'crates/math-util/.github/workflows/ci.yml': 'env:\n  RUST_BACKTRACE: 1\n' })).name, 'logic', 'X5');
  assert.throws(() => discoverCrate(sampleWith({ [MU_LIB]: 'const X: &str = env!("HOME");\n' })), /`env` is refused/);
  // cfg is still read in non-Rust files.
  assert.throws(() => discoverCrate(sampleWith({ 'crates/math-util/src/body.inc': '#[cfg(target_os = "linux")]\n' })), /disallowed cfg predicate/);
});

test('false refusals: let path = ... passes; #[path] and cfg_attr path stay refused', () => {
  for (const ok of ['let path = [a, b];', 'let mut path = vec![a];', 'let path = "a/b";', 'self.path = route;', 'if path == x {}', 'let swap_path = "x";']) assert.deepEqual(lintCfg(ok), [], ok);
  for (const bad of ['#[path = "body.inc"] mod body;', '#[cfg_attr(feature = "a", path = "x.rs")] mod body;', '#[path /* c */ = "x.rs"] mod body;',
    '#[path = /* c */ "x.rs"] mod body;', '#[cfg_attr(feature = "a",\n// c\npath = "x.rs")] mod body;', '#![path = "x"]']) assert.notDeepEqual(lintCfg(bad), [], bad);
});

test('false refusals: env as an identifier and in comments passes; env!, option_env! and aliases stay refused', () => {
  for (const ok of ['fn f(env: &Env) {}', '// reads no env vars', 'let e = ctx.env;', 'struct S { env: u8, file: u8 }', 'let file = 1;']) assert.deepEqual(lintCfg(ok), [], ok);
  for (const bad of ['env!("X")', 'option_env!("X")', 'core::env!("X")', 'r#env!("X")', 'env /* c */ !("X")', 'env // c\n!("X")', 'use core::env as e;',
    'use core::{env as e};', 'fn f() { use core::option_env as o; }', 'macro_rules! m { ($n:ident) => { $n!("X") } }', 'use std::file;']) assert.notDeepEqual(lintCfg(bad), [], bad);
});

test('false refusals: single-quoted [lib] path and an empty default feature list in a helper pass', () => {
  assert.equal(discoverCrate(sampleWith({ [MU]: muToml.replace('path = "src/lib.rs"', "path = 'src/lib.rs'") })).name, 'logic', 'X7');
  assert.equal(discoverCrate(sampleWith({ [MU]: `${muToml}\n[features]\ndefault = []\n` })).name, 'logic', 'X8');
  assert.throws(() => discoverCrate(sampleWith({ [MU]: `${muToml}\n[features]\ndefault = ["x"]\nx = []\n` })), /\[features\] is refused in a path dependency/);
  assert.throws(() => discoverCrate(sampleWith({ [MU]: muToml.replace('path = "src/lib.rs"', "path = 'src/lib.inc'"), 'crates/math-util/src/lib.inc': '' })), /entry points must be \.rs files/);
});

// ---- the repo's own crates and proof files still pass ----

test('R8: every repo crate stages and every good proof and spec file lints clean', () => {
  const REPO = path.join(HERE, '..', '..', '..');
  for (const d of ['docs/case-studies/raydium-cp-swap/crate', 'docs/case-studies/spl-stake-pool/crate', 'packages/share-math/rust-core', 'packages/vault-specs/rust-core',
    'packages/prove/test/fixtures/feature-crate', 'packages/prove/test/fixtures/svm-transfer', 'packages/prove/test/fixtures/workspace-sample/crates/logic',
    'packages/prove/test/fixtures/custom-spec/crate']) {
    const crate = discoverCrate(path.join(REPO, d));
    const dest = tmp();
    stageCrate(crate, dest);
    assert.ok(crate.files.length > 0, d);
  }
  assert.deepEqual(lintUserProof(read(path.join(FIX, 'proofs-good/Withdraw.lean'))), []);
  assert.deepEqual(lintUserProof(read(path.join(FIX, 'custom-spec/proofs/Debit.lean')), { customSpec: true }), []);
  assert.deepEqual(lintCustomSpec(read(path.join(FIX, 'custom-spec/ledger_spec.lean'))), []);
});

test('scalar literals like 32#usize pass; #commands stay refused, also right after a digit', () => {
  // Catches: the R8 `#` rule refusing Aeneas literals (`Array U8 32#usize` in a Pubkey spec), and a fix that lets
  // `2#eval ...` through (Lean lexes `#eval` as its own token, so it ends the term and runs as a command).
  for (const src of ['theorem t (a : Array U8 32#usize) : a = a := rfl\n', 'theorem t : (5#u64).val = 5 := by simp\n', 'theorem t : (0#i128).val = 0 := by simp\n']) {
    assert.deepEqual(lintUserProof(src), [], `proof: ${src}`);
    assert.deepEqual(lintCustomSpec(`namespace CustomSpec\n${src}end CustomSpec\n`).filter((p) => !/mention|refer/i.test(p)), [], `spec: ${src}`);
  }
  for (const src of ['theorem t : 2 = 2#eval (1 : Nat)\n', 'example : 1#check Nat\n', '#guard true\n', 'theorem t : 32#usizeX = 1\n']) refusedBoth(src);
});
