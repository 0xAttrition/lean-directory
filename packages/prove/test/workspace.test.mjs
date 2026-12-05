// A2 (workspace-aware staging) and C7.1 (cfg refusal). Offline: no toolchain needed.
import assert from 'node:assert/strict';
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { lintCfg } from '../src/cfg.mjs';
import { discoverCrate, forceLibManifest, stageCrate, treeSha256 } from '../src/discover.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const FIX = path.join(HERE, 'fixtures');
const SAMPLE = path.join(FIX, 'workspace-sample');
const REPO = path.join(HERE, '..', '..', '..');
const tmp = () => fs.mkdtempSync(path.join(os.tmpdir(), 'prove-ws-'));
const read = (f) => fs.readFileSync(f, 'utf8');

/** Write { 'rel/path': text } under a fresh temp dir. */
function tree(files) {
  const d = tmp();
  for (const [f, text] of Object.entries(files)) {
    fs.mkdirSync(path.dirname(path.join(d, f)), { recursive: true });
    fs.writeFileSync(path.join(d, f), text);
  }
  return d;
}
const pkg = (name, extra = '') => `[package]\nname = "${name}"\nversion = "0.1.0"\nedition = "2021"\n${extra}`;
const lib = 'pub fn f() -> u8 { 1 }\n';
const sample = () => { const d = tmp(); fs.cpSync(SAMPLE, d, { recursive: true }); return d; };
const staged = (crate) => { const d = tmp(); const r = stageCrate(crate, d); return { d, ...r, sha: treeSha256(d) }; };

// ---- single crate: byte-identical to staging before workspaces ----

// The staging rule before A2, written out independently: every file under the crate root (minus target,
// .git, node_modules), sorted by path, with Cargo.toml replaced by its lib-only form.
function oldHashes(dir) {
  const files = fs.readdirSync(dir, { recursive: true }).map((p) => p.replaceAll('\\', '/'))
    .filter((p) => !p.split('/').some((s) => ['target', '.git', 'node_modules'].includes(s)) && fs.statSync(path.join(dir, p)).isFile()).sort();
  const sha = (stagedManifest) => {
    const h = crypto.createHash('sha256');
    for (const f of files) {
      h.update(`${f}\0`);
      h.update(stagedManifest && f === 'Cargo.toml' ? Buffer.from(forceLibManifest(read(path.join(dir, f)))) : fs.readFileSync(path.join(dir, f)));
      h.update('\0');
    }
    return h.digest('hex');
  };
  return { files, source: sha(false), staged: sha(true) };
}

const SINGLE = ['docs/case-studies/raydium-cp-swap/crate', 'docs/case-studies/spl-stake-pool/crate', 'packages/share-math/rust-core',
  'packages/vault-specs/rust-core', 'packages/prove/test/fixtures/feature-crate'];

// Catches: a single crate staged differently (extra root manifest, other paths), which would change every
// existing receipt's sourceSha256.
test('a crate with no workspace and no path dependencies stages byte-identically to before', () => {
  for (const rel of SINGLE) {
    const dir = path.join(REPO, rel);
    const old = oldHashes(dir);
    const crate = discoverCrate(dir);
    assert.deepEqual(crate.files, old.files, rel);
    assert.equal(crate.sourceSha256, old.source, rel);
    const s = staged(crate);
    assert.equal(s.sha, old.staged, rel);
    assert.equal(s.targetRel, '.');
    assert.deepEqual(s.stagedCrates.map((c) => c.path), ['.']);
  }
});

// ---- the workspace sample ----

// Catches: staging only the target (sibling missing), staging the unstaged Anchor member, or keeping the
// original member list (Cargo would then look for programs/anchor and fail offline).
test('workspace sample: target and sibling staged at their workspace paths, Anchor member left out', () => {
  const crate = discoverCrate(path.join(SAMPLE, 'crates', 'logic'));
  assert.equal(crate.name, 'logic');
  assert.equal(crate.targetRel, 'crates/logic');
  assert.deepEqual(crate.crates, [{ name: 'logic', path: 'crates/logic' }, { name: 'math-util', path: 'crates/math-util' }]);
  assert.deepEqual(crate.files, ['Cargo.toml', 'crates/logic/Cargo.toml', 'crates/logic/src/lib.rs', 'crates/math-util/Cargo.toml', 'crates/math-util/src/lib.rs']);
  const s = staged(crate);
  assert.deepEqual(s.stagedCrates, crate.crates);
  const rootToml = read(path.join(s.d, 'Cargo.toml'));
  assert.match(rootToml, /^members = \["crates\/logic","crates\/math-util"\]$/m);
  assert.doesNotMatch(rootToml, /programs\/anchor/);
  assert.match(rootToml, /\[workspace\.package\]\nversion = "0\.1\.0"/);
  assert.match(rootToml, /\[workspace\.dependencies\]\nmath-util = \{ path = "crates\/math-util" \}/);
  assert.match(rootToml, /\[profile\.release\]\noverflow-checks = true/);
  assert.equal(fs.existsSync(path.join(s.d, 'programs')), false);
  assert.equal(read(path.join(s.d, 'crates', 'math-util', 'src', 'lib.rs')), read(path.join(SAMPLE, 'crates', 'math-util', 'src', 'lib.rs')));
  assert.equal(crate.root, path.join(SAMPLE, 'crates', 'logic'));
});

// Catches: hashing only the target crate (a sibling edit would keep the receipt hash), or hashing the
// whole workspace (an unstaged edit would change it).
test('sourceSha256 covers sibling crates and the workspace manifest, not unstaged members', () => {
  const d = sample();
  const at = (...p) => path.join(d, ...p);
  const base = discoverCrate(at('crates', 'logic'));
  const baseStaged = staged(base).sha;
  fs.appendFileSync(at('programs', 'anchor', 'src', 'lib.rs'), '// edit\n');
  assert.equal(discoverCrate(at('crates', 'logic')).sourceSha256, base.sourceSha256);
  assert.equal(staged(discoverCrate(at('crates', 'logic'))).sha, baseStaged);
  fs.appendFileSync(at('crates', 'math-util', 'src', 'lib.rs'), '\n');
  const sib = discoverCrate(at('crates', 'logic'));
  assert.notEqual(sib.sourceSha256, base.sourceSha256);
  assert.notEqual(staged(sib).sha, baseStaged);
  fs.cpSync(path.join(SAMPLE, 'crates', 'math-util'), at('crates', 'math-util'), { recursive: true });
  fs.writeFileSync(at('Cargo.toml'), read(at('Cargo.toml')).replace('edition = "2021"', 'edition = "2018"'));
  assert.notEqual(staged(discoverCrate(at('crates', 'logic'))).sha, baseStaged);
});

// ---- dependency forms ----

const WS = '[workspace]\nmembers = ["crates/*"]\n\n[workspace.dependencies]\nb = { path = "crates/b" }\n';

// Catches: a dependency form the line scan misses, which would leave the sibling unstaged.
test('path dependencies are found in every manifest form', () => {
  const forms = {
    inline: '[dependencies]\nb = { path = "../b" }\n',
    'inline-single-quotes': "[dependencies]\nb = { path = '../b', version = \"0.1\" }\n",
    'dotted path': '[dependencies]\nb.path = "../b"\n',
    'dotted workspace': '[dependencies]\nb.workspace = true\n',
    'inline workspace': '[dependencies]\nb = { workspace = true }\n',
    subtable: '[dependencies.b]\npath = "../b"\n',
    'subtable workspace': '[dependencies.b]\nworkspace = true\n',
    'build-dependencies': '[build-dependencies]\nb = { path = "../b" }\n',
    renamed: '[dependencies]\nmy_b = { package = "b", path = "../b" }\n',
  };
  for (const [form, deps] of Object.entries(forms)) {
    const d = tree({ 'Cargo.toml': WS, 'crates/a/Cargo.toml': pkg('a', deps), 'crates/a/src/lib.rs': lib, 'crates/b/Cargo.toml': pkg('b'), 'crates/b/src/lib.rs': lib });
    assert.deepEqual(discoverCrate(path.join(d, 'crates', 'a')).crates.map((c) => c.path), ['crates/a', 'crates/b'], form);
  }
  // [workspace.dependencies] as a subtable.
  const d = tree({ 'Cargo.toml': '[workspace]\nmembers = ["crates/*"]\n[workspace.dependencies.b]\npath = "crates/b"\n', 'crates/a/Cargo.toml': pkg('a', '[dependencies]\nb.workspace = true\n'),
    'crates/a/src/lib.rs': lib, 'crates/b/Cargo.toml': pkg('b'), 'crates/b/src/lib.rs': lib });
  assert.deepEqual(discoverCrate(path.join(d, 'crates', 'a')).crates.map((c) => c.path), ['crates/a', 'crates/b']);
});

// Catches: a walk that stops at direct dependencies, or loops forever on a cycle.
test('transitive path chains are followed and cycles end', () => {
  const dep = (n) => `[dependencies]\n${n} = { path = "../${n}" }\n`;
  let d = tree({ 'Cargo.toml': '[workspace]\nmembers = ["crates/*"]\n', 'crates/a/Cargo.toml': pkg('a', dep('b')), 'crates/b/Cargo.toml': pkg('b', dep('c')),
    'crates/c/Cargo.toml': pkg('c'), 'crates/a/src/lib.rs': lib, 'crates/b/src/lib.rs': lib, 'crates/c/src/lib.rs': lib });
  assert.deepEqual(discoverCrate(path.join(d, 'crates', 'a')).crates.map((c) => c.path), ['crates/a', 'crates/b', 'crates/c']);
  d = tree({ 'Cargo.toml': '[workspace]\nmembers = ["crates/*"]\n', 'crates/a/Cargo.toml': pkg('a', dep('b')), 'crates/b/Cargo.toml': pkg('b', dep('a')),
    'crates/a/src/lib.rs': lib, 'crates/b/src/lib.rs': lib });
  assert.deepEqual(discoverCrate(path.join(d, 'crates', 'a')).crates.map((c) => c.path), ['crates/a', 'crates/b']);
});

// ---- root packages and excluded crates ----

// Catches: root package staging that restores the original member list, or copies excluded members'
// files because they sit under the root package's directory.
test('a root package target stages its own files only, with the member list pruned', () => {
  const d = tree({
    'Cargo.toml': `${pkg('root')}\n[lib]\ncrate-type = ["cdylib", "lib"]\n\n[workspace]\nmembers = [\n  "programs/anchor",\n  "crates/util",\n]\ndefault-members = ["programs/anchor"]\n\n[dependencies]\nutil = { path = "crates/util" }\n`,
    'src/lib.rs': lib, 'crates/util/Cargo.toml': pkg('util'), 'crates/util/src/lib.rs': lib,
    'programs/anchor/Cargo.toml': pkg('anchor', '[dependencies]\nanchor-lang = "0.31"\n'), 'programs/anchor/src/lib.rs': lib,
  });
  const crate = discoverCrate(d);
  assert.equal(crate.targetRel, '.');
  assert.deepEqual(crate.files, ['Cargo.toml', 'crates/util/Cargo.toml', 'crates/util/src/lib.rs', 'src/lib.rs']);
  const s = staged(crate);
  const root = read(path.join(s.d, 'Cargo.toml'));
  assert.match(root, /^members = \["crates\/util"\]$/m);
  assert.doesNotMatch(root, /programs\/anchor|default-members/);
  assert.match(root, /^crate-type = \["lib"\]$/m);
  assert.match(root, /^\[package\]\nname = "root"/m);
});

// Catches: a root package reached as a dependency staged without its [package] (Cargo would fail) or with
// the original member list.
test('a root package reached as a dependency keeps its package tables', () => {
  const d = tree({
    'Cargo.toml': `${pkg('root')}\n[workspace]\nmembers = ["crates/logic", "programs/anchor"]\n`, 'src/lib.rs': lib,
    'crates/logic/Cargo.toml': pkg('logic', '[dependencies]\nroot = { path = "../.." }\n'), 'crates/logic/src/lib.rs': lib,
    'programs/anchor/Cargo.toml': pkg('anchor'), 'programs/anchor/src/lib.rs': lib,
  });
  const crate = discoverCrate(path.join(d, 'crates', 'logic'));
  assert.deepEqual(crate.crates.map((c) => c.path), ['crates/logic', '.']);
  assert.deepEqual(crate.files, ['Cargo.toml', 'crates/logic/Cargo.toml', 'crates/logic/src/lib.rs', 'src/lib.rs']);
  const root = read(path.join(staged(crate).d, 'Cargo.toml'));
  assert.match(root, /^members = \["crates\/logic"\]$/m);
  assert.match(root, /^name = "root"$/m);
});

// Catches: a workspace root without its own package keeping [package]-level tables, which would make the
// staged root a package with no sources.
test('a virtual workspace root keeps only workspace, profile, patch and replace tables', () => {
  const d = tree({
    'Cargo.toml': 'cargo-features = []\n[workspace]\nmembers = ["crates/a"]\nexclude = [\n  "old",\n]\n[workspace.lints.rust]\nunsafe_code = "forbid"\n[profile.release]\nlto = true\n[patch.crates-io]\nfoo = { git = "https://example.invalid/foo" }\n',
    'crates/a/Cargo.toml': pkg('a'), 'crates/a/src/lib.rs': lib,
  });
  const root = read(path.join(staged(discoverCrate(path.join(d, 'crates', 'a'))).d, 'Cargo.toml'));
  assert.equal(root, 'cargo-features = []\n[workspace]\nmembers = ["crates/a"]\n[workspace.lints.rust]\nunsafe_code = "forbid"\n[profile.release]\nlto = true\n[patch.crates-io]\nfoo = { git = "https://example.invalid/foo" }\n');
});

// Catches: a crate the workspace excludes being staged as a member (Cargo builds it standalone).
test('a crate in the workspace exclude list stages standalone', () => {
  const d = tree({ 'Cargo.toml': '[workspace]\nmembers = ["crates/a"]\nexclude = ["crates/logic"]\n', 'crates/logic/Cargo.toml': pkg('logic'), 'crates/logic/src/lib.rs': lib });
  const crate = discoverCrate(path.join(d, 'crates', 'logic'));
  assert.equal(crate.targetRel, '.');
  assert.deepEqual(crate.files, ['Cargo.toml', 'src/lib.rs']);
});

// ---- refusals ----

/** The sample with one file replaced or added. */
function sampleWith(files) {
  const d = sample();
  for (const [f, text] of Object.entries(files)) {
    fs.mkdirSync(path.dirname(path.join(d, f)), { recursive: true });
    fs.writeFileSync(path.join(d, f), text);
  }
  return path.join(d, 'crates', 'logic');
}
const MU = 'crates/math-util/Cargo.toml';
const muToml = read(path.join(SAMPLE, MU));
const logicToml = read(path.join(SAMPLE, 'crates/logic/Cargo.toml'));

// Each row: what it plants, and the refusal it must produce. Catches a dropped check (the crate would stage).
const REFUSED = [
  ['sibling [features]', { [MU]: `${muToml}\n[features]\nfast = []\n` }, /crates\/math-util\/Cargo\.toml: \[features\] is refused in a path dependency/],
  ['sibling optional dependency', { [MU]: `${muToml}x = { path = "../x", optional = true }\n`, 'crates/x/Cargo.toml': pkg('x'), 'crates/x/src/lib.rs': lib }, /optional dependency x is refused/],
  ['target-specific dependencies in a sibling', { [MU]: `${muToml}\n[target.'cfg(target_os = "solana")'.dependencies]\nfoo = "1"\n` }, /\[target\.cfg\(target_os=solana\)\.dependencies\] is refused/],
  ['target-specific dev-dependencies in the target', { 'crates/logic/Cargo.toml': `${logicToml}\n[target.x86_64-unknown-linux-gnu.dev-dependencies]\nfoo = "1"\n` }, /\[target\.x86_64-unknown-linux-gnu\.dev-dependencies\] is refused/],
  ['path [patch] in the workspace root', { 'Cargo.toml': `${read(path.join(SAMPLE, 'Cargo.toml'))}\n[patch.crates-io]\nfoo = { path = "vendor/foo" }\n` }, /\[patch\.crates-io\] has a path entry/],
  ['path [replace] in a sibling', { [MU]: `${muToml}\n[replace]\n"foo:0.1.0" = { path = "../foo" }\n` }, /\[replace\] has a path entry/],
  ['path dev-dependency', { 'crates/logic/Cargo.toml': `${logicToml}\n[dev-dependencies]\nmath-util = { path = "../math-util" }\n` }, /path dev-dependency math-util is refused/],
  ['path dev-dependency through the workspace', { 'crates/logic/Cargo.toml': `${logicToml}\n[dev-dependencies]\nmath-util.workspace = true\n` }, /path dev-dependency math-util is refused/],
  ['path outside the workspace', { [MU]: `${muToml}out = { path = "../../../outside" }\n`, '../outside/Cargo.toml': pkg('out') }, /outside the workspace/],
  ['multi-line inline table', { 'crates/logic/Cargo.toml': `${logicToml}x = { path = "../x",\n  version = "1" }\n` }, /multi-line inline tables are not supported/],
  ['workspace dependency that does not exist', { 'crates/logic/Cargo.toml': `${logicToml}nope.workspace = true\n` }, /\[workspace\.dependencies\] has no nope/],
  ['.cargo/config.toml at the workspace root', { '.cargo/config.toml': '[build]\nrustflags = ["--cfg", "x"]\n' }, /\(\.cargo\)/],
  ['rust-toolchain.toml at the workspace root', { 'rust-toolchain.toml': '[toolchain]\nchannel = "nightly"\n' }, /\(rust-toolchain\.toml\)/],
  ['.lean inside a sibling', { 'crates/math-util/gen/Funs.lean': '' }, /\(crates\/math-util\/gen\/Funs\.lean\)/],
  ['.llbc inside a sibling', { 'crates/math-util/x.llbc': '{}' }, /\(crates\/math-util\/x\.llbc\)/],
  ['.cargo inside a sibling', { 'crates/math-util/.cargo/config.toml': '' }, /\(crates\/math-util\/\.cargo\/config\.toml\)/],
  ['disallowed cfg in a sibling', { 'crates/math-util/src/lib.rs': '#[cfg(target_os = "solana")]\npub fn f() {}\n' }, /crates\/math-util\/src\/lib\.rs:1: disallowed cfg predicate/],
  ['include! in a sibling', { 'crates/math-util/src/lib.rs': 'include!("more.rs");\n' }, /crates\/math-util\/src\/lib\.rs:1: `include` is refused/],
];

for (const [what, files, err] of REFUSED) {
  test(`refused: ${what}`, () => assert.throws(() => discoverCrate(sampleWith(files)), err));
}

// Catches: a planted file in an unstaged member refusing the run (it is not staged, so it is not read).
test('planted files in unstaged members do not refuse the target', () => {
  assert.equal(discoverCrate(sampleWith({ 'programs/anchor/gen/Funs.lean': '', 'programs/anchor/src/x.rs': '#[cfg(unix)] fn f() {}\n' })).name, 'logic');
});

// Catches: a standalone crate whose path dependency escapes its directory being staged (there is no
// workspace root to stage relative to).
test('a crate with no workspace refuses a path dependency outside its directory', () => {
  const d = tree({ 'logic/Cargo.toml': pkg('logic', '[dependencies]\nb = { path = "../b" }\n'), 'logic/src/lib.rs': lib, 'b/Cargo.toml': pkg('b'), 'b/src/lib.rs': lib });
  assert.throws(() => discoverCrate(path.join(d, 'logic')), /outside the crate .*put sibling crates in one Cargo workspace/);
});

// Catches: a symlink being staged (it could point at any file on the host).
test('a symlink in a staged crate is refused', (t) => {
  const d = sample();
  try {
    fs.symlinkSync(path.join(d, 'programs'), path.join(d, 'crates', 'math-util', 'link'), 'junction');
  } catch {
    t.skip('cannot create a symlink here');
    return;
  }
  assert.throws(() => discoverCrate(path.join(d, 'crates', 'logic')), /is a symlink/);
});

// ---- C7.1: cfg scan ----

// Catches: an allowlisted form being refused, which would refuse the existing crates and ordinary code.
test('cfg scan accepts features, test, and all/any/not of them', () => {
  for (const ok of ['#[cfg(feature = "a")]', '#[cfg(not(feature = "signer-check"))]', '#[cfg(all(feature = "a", any(feature = "b", feature = "c")))]',
    '#[cfg(test)]', '#![cfg(test)]', '#[cfg(all(test, feature = "a"))]', '#[cfg_attr(feature = "a", derive(Debug))]', 'if cfg!(feature = "x") {}',
    '#[cfg(any(feature = "a",))]', '#[cfg( feature="a" )]', 'let include_bytes_ok = include_bytes!("x.bin"); let s = include_str!("y");', '// configure', 'config!(x)']) {
    assert.deepEqual(lintCfg(ok), [], ok);
  }
});

// Catches: any refused predicate or form getting through, nested ones included.
test('cfg scan refuses target, debug and not(test) predicates, nested forms and include!', () => {
  const bad = {
    'target_os': '#[cfg(target_os = "solana")]', 'target_arch': '#[cfg(target_arch = "bpf")]', 'debug_assertions': '#[cfg(debug_assertions)]',
    'not(test)': '#[cfg(not(test))]', 'test deep under not': '#[cfg(not(any(feature = "a", test)))]', 'unix': '#[cfg(unix)]',
    'cfg_attr predicate': '#[cfg_attr(unix, derive(Debug))]', 'cfg! macro': 'if cfg!(target_endian = "little") {}',
    'nested cfg in cfg_attr': '#[cfg_attr(feature = "a", cfg(target_os = "linux"))]',
    'nested cfg_attr in cfg_attr': '#[cfg_attr(feature = "a", cfg_attr(windows, allow(x)))]',
    'feature inside all with target': '#[cfg(all(feature = "a", target_pointer_width = "64"))]',
    'not with two args': '#[cfg(not(feature = "a", feature = "b"))]', 'feature without value': '#[cfg(feature)]',
    'escaped feature string': '#[cfg(feature = "a\\"b")]', 'cfg! with brackets': 'if cfg![unix] {}', 'cfg_attr as macro': 'cfg_attr!(x)',
    'cfg through a macro': 'macro_rules! m { ($p:tt) => { #[cfg $p] fn f() {} } }', 'cfg via use alias': 'use core::cfg as c;',
    'include!': 'include!("logic.inc");', 'include via macro': 'm!(include);', 'include in a comment': '// include the fee',
  };
  for (const [what, src] of Object.entries(bad)) assert.equal(lintCfg(src).length > 0, true, what);
  const nested = lintCfg('fn a() {}\n#[cfg_attr(feature = "a", cfg(target_os = "linux"))]\nfn b() {}\n');
  assert.deepEqual(nested.map((p) => p.split(':')[0]), ['2']);
  assert.match(nested[0], /disallowed cfg predicate: cfg\(target_os/);
});

// Catches: a cfg scan that reads only the target crate's files (the sibling route around C7.1).
test('discoverCrate runs the cfg scan over the target too', () => {
  assert.throws(() => discoverCrate(sampleWith({ 'crates/logic/src/lib.rs': `${read(path.join(SAMPLE, 'crates/logic/src/lib.rs'))}\n#[cfg(debug_assertions)]\nfn d() {}\n` })),
    /crates\/logic\/src\/lib\.rs:\d+: disallowed cfg predicate/);
});
