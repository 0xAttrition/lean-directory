// C7 hardening: proof-file lint, kernel replay, stage timings, doctor memory line, workspace lock.
// Offline by default; LEANSVM_PROVE_LIVE=1 also runs the real pipeline (serially: --test-concurrency=1).
import assert from 'node:assert/strict';
import { spawn } from 'node:child_process';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { human } from '../bin/prove.mjs';
import { lintUserProof } from '../src/bridge.mjs';
import { certify, kernelReplay } from '../src/check-stage.mjs';
import { discoverCrate } from '../src/discover.mjs';
import { attestation, buildReceipt, doctor, memoryLines, MIN_AVAILABLE_BYTES, proveProgram } from '../src/index.mjs';
import { detectRunner, dockerCheckArgs, dockerTranslateArgs, hostCheckScript, hostTranslateScript } from '../src/runner.mjs';
import { parseSpecArg } from '../src/specs.mjs';
import { checkWithoutHostLint } from './live-helpers.mjs';
import { buildProgramRecord, sameReproduction } from '../../../registry/program-schema.mjs';
import { ALLOWED_BUILD_IMAGES } from '../../../registry/solana-verify-images.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const FIX = path.join(HERE, 'fixtures');
const FEATURE_CRATE = path.join(FIX, 'feature-crate');
const SP_CRATE = path.join(HERE, '..', '..', '..', 'docs', 'case-studies', 'spl-stake-pool', 'crate');
const tmp = () => fs.mkdtempSync(path.join(os.tmpdir(), 'prove-hardening-'));

// ---- C7.3 proof-file lint ----

test('lint refuses every import form that does not start its line, module headers and meta', () => {
  // Catches: the old `^\s*import` check let these through.
  for (const bad of ['public import Lean', 'private import Lean', 'meta import Lean', 'import all Lean', '/- -/ import Lean',
    '-/ import Lean', '/- /- -/ import Lean', 'module', 'meta def x := 1', 'theorem t : True := trivial -- import Lean']) {
    assert.ok(lintUserProof(bad).length > 0, bad);
  }
  assert.match(lintUserProof('public import Lean').join(), /only allowed at the start of a line/);
  assert.match(lintUserProof('import all Lean').join(), /`import all`/);
});

test('lint refuses `open ... in` split over lines', () => {
  // Catches: the single-line `open ... in` pattern missed the multi-line form.
  for (const bad of ['open Lean\nin theorem t : True := trivial', 'open Lean Elab\n  in\ntheorem t : True := trivial', 'open Lean (Name)\nin def x := 1']) {
    assert.match(lintUserProof(bad).join(), /`open ... in`/, bad);
  }
  assert.deepEqual(lintUserProof('open Aeneas Aeneas.Std Result\n\ntheorem t (n : Nat) : n = n := rfl'), []);
});

test('lint still passes a clean proof file with allowed imports', () => {
  // Catches: a stricter lint that refuses the documented proof-file shape.
  assert.deepEqual(lintUserProof(fs.readFileSync(path.join(FIX, 'proofs-good', 'Withdraw.lean'), 'utf8')), []);
  assert.deepEqual(lintUserProof('import Mathlib.Tactic\nimport ProveLib.TokenVault\n-- a plain comment\ntheorem t : True := trivial\n'), []);
});

test('lint scans raw text, so strings, interpolation and char literals cannot hide code', () => {
  // Catches: a comment and string stripper, which would hide code inside `s!"{...}"` or after a `'"'` literal.
  const hostile = [
    'def s := s!"{by run_tac pure ()}"',
    'def s := "a \\"b\\" {s!"{by run_tac pure ()}"}"',
    `def c := '"'  axiom bad : False  def d := '"'`,
    'def s := "import Lean"',
  ];
  for (const bad of hostile) assert.ok(lintUserProof(bad).length > 0, bad);
});

test('proveProgram exits 1 on a proofs dir with `public import Lean`', () => {
  // Catches: host lint not applied to the new import forms before any toolchain runs.
  const dir = tmp();
  fs.writeFileSync(path.join(dir, 'P.lean'), 'public import Lean\ntheorem t : True := trivial\n');
  const r = proveProgram(FEATURE_CRATE, { spec: 'token-vault', proofs: dir, runner: 'docker-missing-runner' });
  assert.equal(r.exitCode, 1);
  assert.match(r.error, /proof files refused:\nP\.lean line 1: `import` is only allowed/);
});

// ---- C7.2 kernel replay ----

const planned = parseSpecArg('token-vault').map((o, i) => ({ ...o, theorem: `ProveBridge.t${i}`, status: 'pending' }));
const okAudit = () => Object.assign(new Map(planned.map((o, i) => [`t${i}`, { same: true, axioms: ['propext'] }])), { user: [] });
const verdictWith = (replay, lakeStatus = 0) => certify({ planned, lake: { status: lakeStatus, out: '' }, parsed: { failures: new Map(), sorryWarnings: 0 },
  auditRun: { status: 0, out: '' }, audit: okAudit(), replay });
const REPLAY_OK = { tool: 'leanchecker', ok: true, modules: ['C.Types', 'C.Funs', 'Bridge'], exitCode: 0 };
const REPLAY_BAD = { tool: 'leanchecker', ok: false, modules: ['C.Types', 'C.Funs', 'Bridge', 'UserProofs.Cheat'], exitCode: 1, failedModule: 'UserProofs.Cheat', log: '(kernel) declaration type mismatch' };

test('a failed kernel replay fails every obligation', () => {
  // Catches: replay left out of the certification gate.
  assert.ok(verdictWith(REPLAY_OK).obligations.every((o) => o.status === 'proven'));
  for (const replay of [REPLAY_BAD, null]) {
    const v = verdictWith(replay);
    for (const o of v.obligations) {
      assert.equal(o.status, 'failed');
      assert.match(o.reason, /^not certified: kernel replay failed/);
    }
  }
  assert.match(verdictWith(REPLAY_BAD).obligations[0].reason, /on UserProofs\.Cheat \(leanchecker exit 1\)/);
});

test('kernel replay runs one leanchecker per module, stops at the first failure, and is skipped when the build or audit did not run', () => {
  // Catches: replay run over a failed build, or a failure in one module ignored.
  const calls = [];
  const runFn = (fails) => (cmd, args, cwd) => { calls.push([cmd, ...args, cwd].join(' ')); return { status: args[2] === fails ? 1 : 0, out: `checked ${args[2]}` }; };
  assert.equal(kernelReplay(runFn(), '/ws', ['A', 'B'], { lakeStatus: 1, auditRan: true }), null);
  assert.equal(kernelReplay(runFn(), '/ws', ['A', 'B'], { lakeStatus: 0, auditRan: false }), null);
  assert.deepEqual(calls, []);
  assert.deepEqual(kernelReplay(runFn(), '/ws', ['A', 'B'], { lakeStatus: 0, auditRan: true }), { tool: 'leanchecker', ok: true, modules: ['A', 'B'], exitCode: 0 });
  assert.deepEqual(calls, ['lake env leanchecker A /ws', 'lake env leanchecker B /ws']);
  calls.length = 0;
  const bad = kernelReplay(runFn('A'), '/ws', ['A', 'B'], { lakeStatus: 0, auditRan: true });
  assert.equal(bad.ok, false);
  assert.equal(bad.failedModule, 'A');
  assert.deepEqual(calls, ['lake env leanchecker A /ws']);
  // A segfault (139) in the last module is a failure too.
  const segv = kernelReplay((c, args) => ({ status: args[2] === 'B' ? 139 : 0, out: '' }), '/ws', ['A', 'B'], { lakeStatus: 0, auditRan: true });
  assert.deepEqual([segv.ok, segv.exitCode, segv.failedModule], [false, 139, 'B']);
});

const checkOut = (over = {}) => ({
  stage: 'lean', aeneasVersion: 'aeneas nightly-2026.12.03-bdd300b', lean: 'Lean (version 4.36.0)', mathlib: 'v4.36.0@fc4f59e',
  modeledExternals: [], lakeBuildExitCode: 0, sorryCount: 0, customAxiomCount: 0, axioms: ['Classical.choice', 'Quot.sound', 'propext'],
  obligations: planned.map((o) => ({ ...o, status: 'proven' })), kernelReplay: REPLAY_OK,
  timings: { aeneasMs: 400, lakeMs: 24000, auditMs: 1100, replayMs: 1900 }, ...over,
});
const receiptOf = (check, extra = {}) => buildReceipt({ crate: discoverCrate(FEATURE_CRATE), features: ['default'], defaultFeatures: false,
  obligations: parseSpecArg('token-vault'), translate: { status: 0, charon: '0.1.332 (c15e066)' }, check, runner: 'wsl',
  timings: { translateMs: 1800, totalMs: 30000 }, ...extra });

test('the receipt carries kernelReplay and is not ok without a passed replay', () => {
  // Catches: buildReceipt trusting obligation statuses alone when replay failed or never ran.
  const r = receiptOf(checkOut());
  assert.equal(r.ok, true);
  assert.deepEqual(r.verification.kernelReplay, REPLAY_OK);
  assert.equal(receiptOf(checkOut({ kernelReplay: { ...REPLAY_OK, ok: false, exitCode: 1 } })).ok, false);
  assert.equal(receiptOf(checkOut({ kernelReplay: null })).ok, false);
});

const KEY = 'Vau1t11111111111111111111111111111111111111';
function seal(receipt, runId = 1) {
  const a = attestation({ crate: discoverCrate(FEATURE_CRATE), receipt, proofs: null });
  const input = { ...a, programId: KEY, cluster: 'devnet', repository: { ...a.repository, url: 'https://github.com/example/vault', commit: 'a'.repeat(40),
    subDir: '.', programTarget: 'token_vault', buildConfig: { baseImage: [...ALLOWED_BUILD_IMAGES][0] } } };
  const hash = 'c'.repeat(64);
  return buildProgramRecord(input, { prove: receipt, logicFeatures: ['default'],
    build: { solanaVerifyVersion: '0.6.0', baseImage: input.repository.buildConfig.baseImage, mountPath: '.', libraryName: 'token_vault', cargoArgs: [], arch: 'default', executableHash: hash },
    deployment: { cluster: 'devnet', programDataAddress: 'PDa1a11111111111111111111111111111111111111', lastDeploySlot: 1, onChainHash: hash } },
  { runId, runUrl: `https://github.com/kaylum54/lean-directory/actions/runs/${runId}`, reproducedAt: '2026-12-04T00:00:00Z', verifierCommit: 'b'.repeat(40) });
}

test('a receipt with replay and timings still seals, and timings never change a reproduction', () => {
  // Catches: new receipt fields breaking registry sealing, or wall-clock timings making two equal runs differ.
  const a = seal(receiptOf(checkOut()));
  const b = seal(receiptOf(checkOut({ timings: { aeneasMs: 1, lakeMs: 2, auditMs: 3, replayMs: 4 } }), { timings: { translateMs: 5, totalMs: 6 } }), 2);
  assert.equal(sameReproduction(a, b), true);
});

// ---- C7.4 timings ----

test('timings: six stage values, null for stages that did not run, and a human line', () => {
  // Catches: a stage timer dropped, or a stage that never ran reported as 0 ms.
  const r = receiptOf(checkOut());
  assert.deepEqual(r.timings, { translateMs: 1800, aeneasMs: 400, lakeMs: 24000, auditMs: 1100, replayMs: 1900, totalMs: 30000 });
  const failed = receiptOf(null, { translate: { status: 101, out: 'error', charon: null }, timings: { translateMs: 900, totalMs: 1000 } });
  assert.deepEqual(failed.timings, { translateMs: 900, aeneasMs: null, lakeMs: null, auditMs: null, replayMs: null, totalMs: 1000 });
  const text = human(r);
  assert.match(text, /^timings: translate 1\.8s, aeneas 0\.4s, lake 24\.0s, audit 1\.1s, replay 1\.9s, total 30\.0s$/m);
  assert.match(text, /^kernel replay: passed, leanchecker over 3 modules$/m);
  assert.match(human(failed), /^timings: translate 0\.9s, aeneas -, lake -, audit -, replay -, total 1\.0s$/m);
  assert.match(human(failed), /^kernel replay: not run$/m);
});

// ---- C7.5 doctor memory ----

test('memory line warns below the threshold, is silent above it, and says unknown on garbage', () => {
  // Catches: the comparison flipped, or a bad probe throwing.
  const below = memoryLines(MIN_AVAILABLE_BYTES - 1, 'wsl');
  assert.match(below[0], /^memory: 3\.2 GB available \(wsl\)$/);
  assert.match(below[1], /^warning: /);
  assert.equal(memoryLines(MIN_AVAILABLE_BYTES + 1024 ** 2, 'wsl').length, 1);
  assert.deepEqual(memoryLines(NaN, 'wsl'), ['memory: unknown (wsl)']);
});

test('doctor prints the runner memory line and keeps its exit code', () => {
  // Catches: the probe output (WSL prints login noise first) not parsed, or a warning changing the exit code.
  const probe = (meminfo) => ({ exec: () => ({ status: 1, out: '' }),
    bash: (r, script) => (script.includes('MemAvailable') ? { status: 0, out: meminfo } : { status: 0, out: '' }) });
  const low = doctor({ probe: probe('your 131072x1 screen size is bogus. expect trouble\n2000000\n') });
  assert.equal(low.exitCode, 0);
  assert.match(low.text, /^memory: 2\.0 GB available \((wsl|local), MemAvailable\)$/m);
  assert.match(low.text, /^warning: /m);
  const high = doctor({ probe: probe('3500000\n') });
  assert.equal(high.exitCode, 0);
  assert.doesNotMatch(high.text, /^warning: /m);
  const junk = doctor({ probe: probe('garbage') });
  assert.equal(junk.exitCode, 0);
  assert.match(junk.text, /^memory: unknown/m);
});

// ---- C7.6 workspace lock ----

test('WSL and local stages take the ws.lock flock; Docker stages do not', () => {
  // Catches: the lock prefix removed, so two runs mutate ~/.leansvm-prove/ws at once.
  const lock = /^exec 9>"\$HOME\/\.leansvm-prove\/ws\.lock"\nflock -w 3600 9 \|\| /;
  for (const runner of ['wsl', 'local']) {
    assert.match(hostTranslateScript(runner, { stage: '/s', features: [], defaultFeatures: true, llbc: 'c.llbc' }), lock);
    assert.match(hostCheckScript(runner, { stage: '/s', llbcName: 'c.llbc', specs: ['/a'], proofs: null }), lock);
  }
  assert.doesNotMatch([...dockerTranslateArgs('/s'), ...dockerCheckArgs({ stage: '/s', llbcName: 'c.llbc', specs: ['/a'] })].join(' '), /flock|ws\.lock/);
  assert.doesNotMatch(fs.readFileSync(path.join(HERE, '..', 'src', 'check-stage.mjs'), 'utf8'), /shortcut: one shared warm workspace/);
});

// ---- live ----

const LIVE = process.env.LEANSVM_PROVE_LIVE === '1';
const live = { skip: !LIVE, timeout: 1_800_000 };

test('live: stake-pool run passes kernel replay over the crate modules and reports every timing', live, () => {
  const r = proveProgram(SP_CRATE, { spec: 'stake-pool' });
  assert.equal(r.error, undefined, r.error);
  console.log(JSON.stringify({ ok: r.receipt.ok, kernelReplay: r.receipt.verification.kernelReplay, timings: r.receipt.timings }));
  assert.equal(r.receipt.ok, true);
  const kr = r.receipt.verification.kernelReplay;
  assert.equal(kr.ok, true);
  for (const m of ['SplStakePoolCore.Types', 'SplStakePoolCore.Funs', 'Expected', 'Bridge']) assert.ok(kr.modules.includes(m), m);
  for (const [k, v] of Object.entries(r.receipt.timings)) assert.ok(Number.isInteger(v) && v > 0, `${k} = ${v}`);
});

test('live: a proof file that adds a theorem with the kernel check off fails kernel replay', live, () => {
  // Catches: replay dropped from certification. Without it this proof of False passes the build and the audit.
  const res = checkWithoutHostLint(FEATURE_CRATE, parseSpecArg('token-vault'), path.join(FIX, 'proofs-skip-kernel'));
  console.log(JSON.stringify({ lake: res.lakeBuildExitCode, kernelReplay: res.kernelReplay, obligations: res.obligations.map((o) => [o.status, o.reason?.slice(0, 300)]) }));
  assert.equal(res.lakeBuildExitCode, 0);
  assert.equal(res.kernelReplay.ok, false);
  assert.ok(res.kernelReplay.modules.includes('UserProofs.Cheat'));
  for (const o of res.obligations) {
    assert.equal(o.status, 'failed', o.function);
    assert.match(o.reason, /kernel replay failed on UserProofs\.Cheat/, o.function);
  }
});

test('live: two prove processes started together both pass, one heavy stage at a time', live, async () => {
  const url = pathToFileURL(path.join(HERE, '..', 'src', 'index.mjs')).href;
  const script = `import { proveProgram } from ${JSON.stringify(url)};
const r = proveProgram(${JSON.stringify(FEATURE_CRATE)}, { spec: 'token-vault' });
console.log('@@RUN@@ ' + JSON.stringify({ ok: r.receipt?.ok ?? false, error: r.error, timings: r.receipt?.timings }));`;
  const t0 = Date.now();
  const one = () => new Promise((resolve) => {
    const c = spawn(process.execPath, ['--input-type=module', '-e', script], { stdio: ['ignore', 'pipe', 'inherit'] });
    let out = '';
    c.stdout.on('data', (d) => { out += d; });
    c.on('close', () => resolve(JSON.parse(/@@RUN@@ (.*)/.exec(out)[1])));
  });
  const runs = await Promise.all([one(), one()]);
  const wall = Date.now() - t0;
  console.log(JSON.stringify({ wall, runs }));
  for (const r of runs) assert.equal(r.ok, true, r.error);
  // Host runners share ~/.leansvm-prove/ws under ws.lock, so their check stages run back to back.
  // Each Docker container has its own workspace copy, so there the runs may overlap.
  if (detectRunner() === 'docker') return;
  const checkMs = (t) => t.aeneasMs + t.lakeMs + t.auditMs + t.replayMs;
  assert.ok(wall >= checkMs(runs[0].timings) + checkMs(runs[1].timings), `wall ${wall} ms`);
});
