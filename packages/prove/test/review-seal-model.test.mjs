// Adversarial review of --seal / --assume-returns / --model (REVIEW-seal-model.md). Each test fails on the
// reviewed code and passes once its finding is fixed.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { CONTRACT_STATES, proveProgram } from '../src/index.mjs';
import { parseModelArg, redirectBody } from '../src/model.mjs';
import { modelTestScript, translateScript } from '../src/runner.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const CRATE = path.join(HERE, 'fixtures', 'model-crate');

const proven = (extra = {}) => ({
  stage: 'lean', lakeBuildExitCode: 0, sorryCount: 0, customAxiomCount: 0, axioms: ['propext'], modeledExternals: [],
  kernelReplay: { tool: 'leanchecker', ok: true, modules: ['M'], exitCode: 0 }, timings: {}, sealed: [], contracts: [],
  obligations: [{ function: 'key::Key::digest', status: 'proven', theorem: 'ProveBridge.key_Key_digest_no_panic' }], ...extra,
});

function run(opts, { testsOut = '', status = 0, check = proven(), runner = 'docker' } = {}) {
  return proveProgram(CRATE, { spec: 'no-panic=key::Key::digest', ...opts, stages: {
    detectRunner: () => runner,
    // After the fix the model tests are their own stage; both stages return the crate-controlled text.
    runModelTests: () => ({ status, out: testsOut }),
    runTranslate: (_r, o) => { fs.writeFileSync(path.join(o.stage, 'llbc', o.llbc), '{}'); return { status, out: testsOut, charon: 'c' }; },
    runCheck: () => ({ result: check, out: '' }),
  } });
}

// B1. The pass marker is matched anywhere in the translate output, which also carries rustc diagnostics from the
// Charon build. A source snippet in a warning is crate-controlled text, so a crate with no model test at all
// gets a "tested model" line naming a test that never ran.
test('B1: a @@MODEL_TEST_OK@@ marker inside a rustc warning snippet does not count as a passing test', () => {
  const out = [
    '@@CHARON_VERSION@@ 0.1',
    'warning: unused variable: `s`',
    ' --> src/key.rs:9:13',
    '  |',
    '9 |         let s = "@@MODEL_TEST_OK@@ key::tests::digest_safe_forged";',
  ].join('\n');
  const r = run({ models: ['key::Key::digest=digest_safe'] }, { testsOut: out });
  assert.match(String(r.error), /no passing test/, `accepted a forged test: ${JSON.stringify(r.receipt?.assumptions?.models)}`);
});

// B2. `cargo test` runs the crate's code inside "$W", the very tree Charon then translates. A test may rewrite
// any source file there (CARGO_MANIFEST_DIR), so the proof is about code that sourceSha256 does not identify.
test('B2: Charon reads a tree the model tests could not write to', () => {
  // After the fix: the tests are their own script (their own container under Docker) and run no Charon; the
  // translate script runs no crate code.
  const s = translateScript({ src: '/src', out: '/out', home: '/h', features: [], defaultFeatures: true, llbc: 'c.llbc', overlay: '/overlay' });
  assert.ok(!s.includes('" test --offline'), 'cargo test runs in the tree Charon translates');
  const t = modelTestScript({ src: '/src', home: '/h', features: [], defaultFeatures: true, models: ['digest_safe'], nonce: '0123456789abcdef' });
  assert.ok(t.includes('" test --offline') && !t.includes('charon cargo'));
});

// B3. --model makes the prover execute the crate's own code (cargo test). Build scripts and proc macros are
// refused precisely so no crate code runs; on a wsl/local runner the tests run unsandboxed as the user and can
// rewrite ~/.leansvm-prove (charon, aeneas, the Lean toolchain) that later stages trust.
test('B3: --model is refused on a runner without isolation', () => {
  const r = run({ models: ['key::Key::digest=digest_safe'] }, { runner: 'local', testsOut: '@@MODEL_TEST_OK@@ key::tests::digest_safe_matches_digest\n' });
  assert.ok(r.error, 'ran the crate\'s tests on the host without isolation');
});

// B4. A stated contract on the very function the obligation is about makes the proof circular: the contract
// says it returns, the def is `ok (ret ..)`, and the receipt says "proven ..., given 1 stated contract".
test('B4: a contract on an obligation function is refused', () => {
  const r = run({ seal: ['crate::key::Key::digest'], assumeReturns: ['key::Key::digest'] },
    { check: proven({ sealed: ['model_crate::key::{model_crate::key::Key}::digest'], contracts: ['key::Key::digest'] }) });
  assert.ok(r.error, `proved digest given a contract that digest returns: ${r.receipt?.proven?.[0]}`);
});

// B5. `def F := fun xs => ok (F.ret xs)` makes F a pure function of its Lean arguments: two calls with equal
// arguments give equal values. A sealed Solana helper that reads account data through RefCell (or a clock, or
// a counter) is not; `let a = bal(acc); transfer(acc); let b = bal(acc); a.checked_sub(b).unwrap()` proves
// panic-free in Lean and panics on chain. The receipt says "Nothing about the value it returns is used".
test('B5: the contract text discloses that equal inputs are assumed to give equal results', () => {
  assert.match(CONTRACT_STATES, /same (inputs?|arguments)|deterministic|pure function/i, CONTRACT_STATES);
});

// S1. redirectBody finds `fn digest` anywhere in the file and never checks which impl it is in. With
// Key::digest defined in another file, it silently models Other::digest while the receipt says Key::digest.
test('S1: redirectBody refuses a fn of the same name in a different impl', () => {
  const src = [
    'pub struct Other;',
    'impl Other {',
    '    pub fn digest(&self, salt: u8) -> u8 { salt.wrapping_add(1) }',
    '}',
    'impl crate::key::Key {',
    '    pub fn digest_safe(&self, salt: u8) -> u8 { salt }',
    '}',
  ].join('\n');
  assert.throws(() => redirectBody(src, 'src/key.rs', parseModelArg('key::Key::digest=digest_safe')), /impl|Key/);
});

// S2. A model under #[cfg(test)] is what the differential test calls, but not what Charon translates (cfg(test)
// is off there): `self.digest_safe(..)` then resolves to some other item, e.g. a trait method with a default
// body defined in another file. The test vouches for one function, the proof uses another.
test('S2: redirectBody refuses a model (or original) behind a #[cfg] attribute', () => {
  const src = [
    'pub struct Key { pub bytes: [u8; 4] }',
    'impl Key {',
    '    pub fn digest(&self, salt: u8) -> u8 { salt }',
    '    #[cfg(test)]',
    '    pub fn digest_safe(&self, salt: u8) -> u8 { salt }',
    '}',
  ].join('\n');
  assert.throws(() => redirectBody(src, 'src/key.rs', parseModelArg('key::Key::digest=digest_safe')), /cfg/);
});
