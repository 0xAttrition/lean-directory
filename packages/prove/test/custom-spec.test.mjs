// A3 custom specs (--spec-file). Offline tests run everywhere; LEANSVM_PROVE_LIVE=1 also runs Audit.lean on
// small plain-Lean modules (fixtures/custom-spec/audit) to check the CustomSpec axiom audit and the mention check.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import * as bridge from '../src/bridge.mjs';
import { createHash } from 'node:crypto';
import os from 'node:os';
import { human, parseArgs } from '../bin/prove.mjs';
import { certify } from '../src/check-stage.mjs';
import { discoverCrate } from '../src/discover.mjs';
import { buildReceipt, proveProgram, readSpecFile } from '../src/index.mjs';
import { bash, checkArgs, detectRunner, dockerCheckArgs, hostCheckScript, toDockerPath, toWslPath } from '../src/runner.mjs';
import * as specs from '../src/specs.mjs';
import { checkWithoutHostLint } from './live-helpers.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const FIX = path.join(HERE, 'fixtures', 'custom-spec');
const read = (f) => fs.readFileSync(f, 'utf8').replace(/\r\n/g, '\n');
const LIVE = process.env.LEANSVM_PROVE_LIVE === '1';

test('no Lean Directory spec or family slug is "author" or starts with "author."', () => {
  for (const slug of [...Object.keys(specs.SPECS), ...Object.keys(specs.FAMILIES)]) {
    assert.ok(slug !== 'author' && !slug.startsWith('author.'), slug);
  }
});

test('fixture: the crate stages, the mutation target is unique, and proof files may not import CustomSpec outside an author run', () => {
  assert.equal(discoverCrate(path.join(FIX, 'crate')).name, 'custom_spec_sample');
  // The live mutation test turns `amount > balance` into `amount >= balance` (debit of the whole balance then fails).
  assert.equal(read(path.join(FIX, 'crate', 'src', 'lib.rs')).split('amount > balance').length, 2);
  // The spec file passes the proof-file lint (lintCustomSpec adds sorry, admit and generated-module imports).
  assert.deepEqual(bridge.lintUserProof(read(path.join(FIX, 'ledger_spec.lean'))), []);
  assert.ok(Buffer.byteLength(read(path.join(FIX, 'ledger_spec.lean'))) < 64 * 1024);
  // The default (Lean Directory) proof lint refuses the CustomSpec import; only an author run may allow it.
  assert.deepEqual(bridge.lintUserProof(read(path.join(FIX, 'proofs', 'Debit.lean'))), ['line 1: import CustomSpec is not allowed']);
  // The hostile files get past the host lint, so the Lean side has to catch them on its own.
  for (const f of ['vacuous_spec.lean', 'sneak_spec.lean']) assert.deepEqual(bridge.lintUserProof(read(path.join(FIX, 'hostile', f))), [], f);
});

const runner = LIVE ? detectRunner() : null;

test('live: Audit.lean reports CustomSpec axioms (unused sorry included) and says only whether the statement mentions the function',
  { skip: !(LIVE && (runner === 'wsl' || runner === 'local')) && 'needs LEANSVM_PROVE_LIVE=1 and a wsl or local runner', timeout: 600_000 }, () => {
    const p = runner === 'wsl' ? toWslPath : (x) => x;
    const q = (s) => `'${s.replace(/'/g, `'\\''`)}'`;
    const script = `set -- ${q(p(path.join(FIX, 'audit')))} ${q(p(path.join(HERE, '..', 'lean', 'Audit.lean')))}\n${read(path.join(FIX, 'audit', 'audit-check.sh'))}`;
    const r = bash(runner, script);
    assert.equal(r.status, 0, r.out.slice(-3000));
    const scenarios = Object.fromEntries(r.out.split('@@SCENARIO@@ ').slice(1).map((s) => [s.split('\n')[0].trim(), bridge.parseAudit(s)]));
    const refs = (s) => Object.fromEntries([...s.matchAll(/^@@AUDIT_REF@@ (\S+) (true|false)$/gm)].map((m) => [m[1], m[2] === 'true']));
    const outOf = (name) => r.out.split('@@SCENARIO@@ ').find((s) => s.startsWith(name));
    for (const name of ['clean', 'sneak']) {
      // Tautology and impossible precondition pass: this is a mention check, not a vacuity check.
      assert.deepEqual(refs(outOf(name)), { ledger_debit_refines: true, wrapped_refines: true, vacuous_refines: false, other_refines: false,
        taut_refines: true, impossible_refines: true, missing_refines: false }, name);
      assert.equal(scenarios[name].get('ledger_debit_refines').same, true);
      assert.equal(scenarios[name].get('missing_refines').same, false);
    }
    assert.deepEqual(scenarios.clean.user, []);
    assert.deepEqual(scenarios.sneak.user, ['sorryAx']);
  });

const debitDefs = new Map([['ledger.debit', 'def ledger.debit (balance amount : U64) : Result (Option U64) := do\n  ok none']]);
const AUTHOR = [{ slug: 'author.debit', function: 'ledger::debit' }];

test('phase 2: parseSpecArg keeps author specs all-or-none and bound to an explicit function', () => {
  const p = (arg, hasSpecFile) => specs.parseSpecArg(arg, { hasSpecFile });
  assert.deepEqual(p('author.debit=ledger::debit', true), AUTHOR);
  assert.throws(() => p('token-vault.withdraw,author.x=m::f', true), /mix/);
  assert.throws(() => p('author.debit=ledger::debit', false), /--spec-file is required/);
  assert.throws(() => p('token-vault.withdraw', true), /--spec-file .*author\./);
  assert.throws(() => p('author.debit', true), /=<rust::path>|function/);
  assert.throws(() => p('author.Debit=ledger::debit', true), /author/);
  assert.throws(() => p('author.=ledger::debit', true), /author/);
});

test('phase 2: lintCustomSpec is the proof lint plus sorry, admit, generated-module imports and a 64 KiB cap', () => {
  assert.deepEqual(bridge.lintCustomSpec(read(path.join(FIX, 'ledger_spec.lean'))), []);
  for (const bad of ['theorem t : False := by sorry', 'theorem t : False := by admit', 'axiom a : False', 'set_option pp.all true',
    'import UserProofs.X', 'import Expected', 'import Bridge', 'import CustomSpec', 'public import Lean', `-- ${'x'.repeat(64 * 1024)}`]) {
    assert.ok(bridge.lintCustomSpec(bad).length > 0, bad.slice(0, 40));
  }
  assert.ok(bridge.lintCustomSpec(read(path.join(FIX, 'hostile', 'sneak_spec.lean'))).length > 0);
  assert.deepEqual(bridge.lintUserProof(read(path.join(FIX, 'proofs', 'Debit.lean')), { customSpec: true }), []);
});

test('phase 2: bridgeLean names _root_.CustomSpec.<op>_spec and imports CustomSpec only in an author run', () => {
  const userProofs = { modules: ['UserProofs.Debit'], theorems: new Set(['ledger_debit_refines']) };
  const b = bridge.bridgeLean({ module: 'CustomSpecSample', ns: 'custom_spec_sample', defs: debitDefs, obligations: AUTHOR, userProofs, customSpec: true });
  assert.match(b.text, /^import CustomSpec$/m);
  assert.match(b.text, /theorem ledger_debit_refines : _root_\.CustomSpec\.debit_spec :=\s+UserProofs\.ledger_debit_refines/);
  assert.match(b.expected, /^import CustomSpec$/m);
  assert.match(b.expected, /theorem ledger_debit_refines : _root_\.CustomSpec\.debit_spec := by sorry/);
  assert.doesNotMatch(b.expected, /UserProofs/);
  const none = bridge.bridgeLean({ module: 'CustomSpecSample', ns: 'custom_spec_sample', defs: debitDefs, obligations: AUTHOR, customSpec: true });
  // 0.5.1: with no proof file, the shared script tries the author statement; Expected is unchanged.
  assert.equal(none.planned[0].status, 'pending');
  assert.match(none.text, /theorem ledger_debit_refines : _root_\.CustomSpec\.debit_spec :=\n {2}by\n {2}unfold _root_\.CustomSpec\.debit_spec\n {2}prove_refines \[custom_spec_sample\.ledger\.debit\] \[_root_\.CustomSpec\.debit_spec\]\n/);
  assert.match(none.expected, /theorem ledger_debit_refines : _root_\.CustomSpec\.debit_spec := by sorry/);
  assert.equal(none.ranges[0].end - none.ranges[0].start, 5, 'the range covers every line of the generated proof');
  const builtIn = bridge.bridgeLean({ module: 'M', ns: 'm', defs: new Map([['token_vault.withdraw', '']]), obligations: [{ slug: 'token-vault.withdraw', function: 'token_vault::withdraw' }] });
  assert.doesNotMatch(builtIn.text + builtIn.expected, /CustomSpec/);
  assert.match(bridge.lakefile('CustomSpecSample', true, true), /name = "CustomSpec"\nsrcDir = "custom"/);
  assert.doesNotMatch(bridge.lakefile('CustomSpecSample', true, false), /CustomSpec"/);
});

test('phase 2: parseAudit reads @@AUDIT_REF@@ lines; missing or duplicate lines are visible to the certifier', () => {
  const a = bridge.parseAudit('@@AUDIT@@ x_refines true \n@@AUDIT_REF@@ x_refines true\n@@AUDIT_USER@@ \n');
  assert.deepEqual([...a.refs], [['x_refines', [true]]]);
  assert.deepEqual([...bridge.parseAudit('@@AUDIT_REF@@ x true\n@@AUDIT_REF@@ x false\n').refs], [['x', [true, false]]]);
  assert.equal(bridge.parseAudit('@@AUDIT@@ x true \n').refs.size, 0);
});

// ---- phase 2 hub wiring: certify, receipt, staging, runner args ----

const PLANNED = AUTHOR.map((o) => ({ ...o, theorem: 'ProveBridge.ledger_debit_refines', status: 'pending' }));
const verdict = (refs) => certify({ planned: PLANNED, lake: { status: 0, out: '' }, parsed: { failures: new Map(), sorryWarnings: 0 }, auditRun: { status: 0, out: '' },
  audit: Object.assign(new Map([['ledger_debit_refines', { same: true, axioms: ['propext'] }]]), { user: [], ...(refs && { refs: new Map(refs) }) }),
  replay: { tool: 'leanchecker', ok: true, modules: ['Bridge'], exitCode: 0 } });

test('certify: an author obligation needs exactly one true mention result, and no stray ones', () => {
  // Catches: the mention gate left out of certify, or a missing, duplicate or stray @@AUDIT_REF@@ line read as a pass.
  assert.equal(verdict([['ledger_debit_refines', [true]]]).obligations[0].status, 'proven');
  const reason = (refs) => verdict(refs).obligations[0].reason;
  assert.match(reason([['ledger_debit_refines', [false]]]), /does not mention ledger::debit \(author spec mention check\)/);
  assert.match(reason(undefined), /audit reported 0 mention results/);
  assert.match(reason([['ledger_debit_refines', [true, true]]]), /audit reported 2 mention results/);
  assert.match(reason([['ledger_debit_refines', [true]], ['other_refines', [true]]]), /mention results that do not match the author obligations/);
});

const SHA = 'ab'.repeat(32);
const authorReceipt = (customSpec) => buildReceipt({ crate: discoverCrate(path.join(FIX, 'crate')), features: [], defaultFeatures: true,
  obligations: AUTHOR, translate: { status: 0, charon: '0.1.332 (c15e066)' }, runner: 'wsl', timings: { translateMs: 1, totalMs: 2 }, customSpec,
  check: { stage: 'lean', aeneasVersion: 'a', lean: 'Lean (version 4.36.0)', mathlib: 'm', modeledExternals: [], lakeBuildExitCode: 0, sorryCount: 0, customAxiomCount: 0,
    axioms: ['propext'], obligations: AUTHOR.map((o) => ({ ...o, status: 'proven' })), kernelReplay: { tool: 'leanchecker', ok: true, modules: ['Bridge'], exitCode: 0 }, timings: {} } });

test('author receipt: names the spec file and hash, never says refines, and drops the Lean Directory spec trust line', () => {
  // Catches: an author run reported in Lean Directory wording, or the spec hash left out of the receipt.
  const r = authorReceipt({ file: 'ledger_spec.lean', sha256: SHA });
  assert.equal(r.ok, true);
  assert.deepEqual(r.customSpec, { file: 'ledger_spec.lean', sha256: SHA });
  assert.deepEqual(Object.keys(r), ['ok', 'mode', 'runner', 'targetDir', 'gitCommit', 'toolchains', 'buildConfig', 'coverage', 'obligations', 'verification', 'proven', 'trusted', 'timings', 'customSpec']);
  assert.doesNotMatch(r.proven.join('\n'), /\brefines?\b/);
  assert.match(r.proven[0], /author-supplied statement author\.debit in ledger_spec\.lean \(sha256 abababababab\)/);
  assert.doesNotMatch(r.trusted.join('\n'), /Lean Directory spec definitions/);
  assert.ok(r.trusted.some((t) => t.includes(SHA) && /not reviewed by Lean Directory/.test(t)));
  assert.match(human(r), /^author spec ledger_spec\.lean sha256 abababababab: what was proved is what that file states/m);
});

test('the spec file is read once: swapping it after the read changes neither the staged copy nor the hash', () => {
  // Catches: the runner given the caller's path (re-read after lint), or the hash taken from a second read.
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'r3-swap-'));
  const specFile = path.join(dir, 'ledger_spec.lean');
  const original = fs.readFileSync(path.join(FIX, 'ledger_spec.lean'));
  fs.writeFileSync(specFile, original);
  let staged = null;
  const r = proveProgram(path.join(FIX, 'crate'), { spec: 'author.debit=ledger::debit', specFile, proofs: path.join(FIX, 'proofs'), stages: {
    detectRunner: () => 'local',
    runTranslate: (_runner, { stage, llbc }) => {
      fs.writeFileSync(specFile, fs.readFileSync(path.join(FIX, 'hostile', 'sneak_spec.lean')));
      fs.writeFileSync(path.join(stage, 'llbc', llbc), '{}');
      return { status: 0, out: '', charon: 'c' };
    },
    runCheck: (_runner, opts) => {
      assert.notEqual(path.resolve(opts.specFile), path.resolve(specFile));
      staged = fs.readFileSync(opts.specFile);
      return { result: { stage: 'aeneas', aeneasVersion: 'a', exitCode: 1, log: 'stub', timings: {} }, out: '' };
    },
  } });
  assert.equal(r.error, undefined);
  assert.deepEqual(staged, original);
  assert.equal(r.receipt.customSpec.sha256, createHash('sha256').update(original).digest('hex'));
  assert.equal(r.receipt.ok, false);
});

test('readSpecFile refuses a non-.lean path, a symlink and a lint failure; proveProgram refuses before any stage runs', () => {
  // Catches: the spec file read through a link, or lintCustomSpec skipped on the host.
  const dir = fs.mkdtempSync(path.join(os.tmpdir(), 'r3-read-'));
  const good = path.join(dir, 'spec.lean');
  fs.copyFileSync(path.join(FIX, 'ledger_spec.lean'), good);
  assert.equal(readSpecFile(good).customSpec.file, 'spec.lean');
  fs.copyFileSync(good, path.join(dir, 'spec.txt'));
  assert.throws(() => readSpecFile(path.join(dir, 'spec.txt')), /must be a \.lean file/);
  fs.copyFileSync(path.join(FIX, 'hostile', 'sneak_spec.lean'), path.join(dir, 'sneak.lean'));
  assert.throws(() => readSpecFile(path.join(dir, 'sneak.lean')), /spec file refused:\nsneak\.lean line \d+: /);
  let linked = true;
  try { fs.symlinkSync(good, path.join(dir, 'link.lean')); } catch { linked = false; }
  if (linked) assert.throws(() => readSpecFile(path.join(dir, 'link.lean')), /link|ELOOP/);
  const never = () => { throw new Error('a stage ran'); };
  const r = proveProgram(path.join(FIX, 'crate'), { spec: 'author.debit=ledger::debit', specFile: path.join(dir, 'sneak.lean'), proofs: path.join(FIX, 'proofs'),
    stages: { detectRunner: never, runTranslate: never, runCheck: never } });
  assert.equal(r.exitCode, 1);
  assert.match(r.error, /spec file refused/);
});

test('runner args carry the staged spec file: --spec-file on the host, a read-only /custom-spec.lean mount in Docker', () => {
  // Catches: the spec file dropped between proveProgram and check-stage.mjs.
  const base = { pkg: '/p', llbc: '/l', obligationsFile: '/o', specs: ['/s'], home: '/h' };
  assert.deepEqual(checkArgs({ ...base, specFile: '/x/CustomSpec.lean' }).slice(-2), ['--spec-file', '/x/CustomSpec.lean']);
  assert.doesNotMatch(checkArgs(base).join(' '), /spec-file/);
  const stage = fs.mkdtempSync(path.join(os.tmpdir(), 'r3-args-'));
  const d = dockerCheckArgs({ stage, llbcName: 'x.llbc', specs: [], specFile: path.join(stage, 'CustomSpec.lean') });
  assert.ok(d.includes(`${toDockerPath(path.join(stage, 'CustomSpec.lean'))}:/custom-spec.lean:ro`));
  assert.deepEqual(d.slice(-2), ['--spec-file', '/custom-spec.lean']);
  assert.match(hostCheckScript('local', { stage, llbcName: 'x.llbc', specs: [], specFile: path.join(stage, 'CustomSpec.lean') }), /'--spec-file' '[^']*CustomSpec\.lean'/);
  assert.equal(parseArgs(['c', '--spec-file', 's.lean']).specFile, 's.lean');
  assert.throws(() => parseArgs(['c', '--spec-file']), /needs a value/);
});

// ---- live: the full pipeline on the fixture crate (LEANSVM_PROVE_LIVE=1) ----

const liveProve = { skip: !LIVE && 'needs LEANSVM_PROVE_LIVE=1', timeout: 3_600_000 };
const proveDebit = (crateDir, specFile = path.join(FIX, 'ledger_spec.lean')) => proveProgram(crateDir,
  { spec: 'author.debit=ledger::debit', specFile, proofs: path.join(FIX, 'proofs') });
const brief = (r) => JSON.stringify({ error: r.error, ok: r.receipt?.ok, customSpec: r.receipt?.customSpec, replay: r.receipt?.verification.kernelReplay?.modules,
  obligations: r.receipt?.obligations.map((o) => [o.status, o.reason?.slice(0, 1500)]) });

test('live: the fixture crate proves its author spec; the receipt names the spec file hash and replay covers CustomSpec', liveProve, () => {
  const r = proveDebit(path.join(FIX, 'crate'));
  console.log(brief(r));
  assert.equal(r.error, undefined, r.error);
  assert.equal(r.receipt.ok, true);
  assert.equal(r.receipt.customSpec.sha256, createHash('sha256').update(fs.readFileSync(path.join(FIX, 'ledger_spec.lean'))).digest('hex'));
  assert.ok(r.receipt.verification.kernelReplay.modules.includes('CustomSpec'));
  assert.equal(r.exitCode, 0);
});

test('live: a bug in the function fails its author spec', liveProve, () => {
  const d = fs.mkdtempSync(path.join(os.tmpdir(), 'r3-mut-'));
  fs.cpSync(path.join(FIX, 'crate'), d, { recursive: true });
  const lib = path.join(d, 'src', 'lib.rs');
  fs.writeFileSync(lib, read(lib).replace('amount > balance', 'amount >= balance'));
  const r = proveDebit(d);
  console.log(brief(r));
  assert.equal(r.error, undefined, r.error);
  assert.equal(r.receipt.ok, false);
  assert.equal(r.receipt.obligations[0].status, 'failed');
  assert.equal(r.exitCode, 1);
});

test('live: hostile spec files fail when checked without the host lint', liveProve, () => {
  const crate = path.join(FIX, 'crate');
  const show = (name, res) => console.log(name, JSON.stringify({ lake: res.lakeBuildExitCode, sorry: res.sorryCount, obligations: res.obligations.map((o) => [o.status, o.reason?.slice(0, 600)]) }));
  // An unused sorry in the spec file: the audit reports sorryAx in a CustomSpec declaration.
  const sneak = checkWithoutHostLint(crate, AUTHOR, path.join(FIX, 'proofs'), path.join(FIX, 'hostile', 'sneak_spec.lean'));
  show('sneak', sneak);
  assert.equal(sneak.obligations[0].status, 'failed');
  assert.match(sneak.obligations[0].reason, /spec file declaration depends on axioms outside the allowed set: sorryAx/);
  // A spec that never names the function: it builds and matches Expected.lean; the mention check fails it.
  const vacuous = checkWithoutHostLint(crate, AUTHOR, path.join(FIX, 'hostile', 'proofs-vacuous'), path.join(FIX, 'hostile', 'vacuous_spec.lean'));
  show('vacuous', vacuous);
  assert.equal(vacuous.obligations[0].status, 'failed');
  assert.match(vacuous.obligations[0].reason, /does not mention ledger::debit \(author spec mention check\)/);
  // A proof file that declares its own ProveBridge.CustomSpec.debit_spec: the bridge names _root_, so it cannot stand in.
  const shadow = checkWithoutHostLint(crate, AUTHOR, path.join(FIX, 'hostile', 'proofs-shadow'), path.join(FIX, 'ledger_spec.lean'));
  show('shadow', shadow);
  assert.equal(shadow.obligations[0].status, 'failed');
  // It fails before the statement audit: the Bridge line itself does not typecheck against _root_.CustomSpec.debit_spec.
  assert.match(shadow.obligations[0].reason, /Type mismatch[\s\S]*_root_\.CustomSpec\.debit_spec/);
});

test('bridgeLean refuses a run that mixes author and Lean Directory obligations', () => {
  // Catches: a caller bypassing parseSpecArg and building one Bridge with both kinds.
  const mixed = [...AUTHOR, { slug: 'token-vault.withdraw', function: 'token_vault::withdraw' }];
  assert.throws(() => bridge.bridgeLean({ module: 'M', ns: 'm', defs: debitDefs, obligations: mixed, customSpec: true }));
  assert.throws(() => bridge.bridgeLean({ module: 'M', ns: 'm', defs: debitDefs, obligations: AUTHOR, customSpec: false }));
});
