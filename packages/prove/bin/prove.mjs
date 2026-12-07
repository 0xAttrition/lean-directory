#!/usr/bin/env node
// lean-solana prove <dir> --spec <slugs> [--json] [--proofs <dir>] [--features <list>] [--no-default-features]
//                   [--wrappers <anchor-dir>] [--emit-attestation <path>] [--runner wsl|local|docker]
// lean-solana prove doctor | setup | audit-annotations <dir>
// Exit: 0 all obligations proven, 1 a proof, lint or input failed, 2 the toolchain is unavailable.
import { pathToFileURL } from 'node:url';
import { auditAnnotations, DEFAULT_LEAN_DIRS, doctor, proveProgram, setup } from '../src/index.mjs';
import { scaffold } from '../src/scaffold.mjs';

const USAGE = `usage:
  lean-solana prove <crate-dir> --spec <slug[,slug]> [--json] [--proofs <dir>]
                    [--features <list>] [--no-default-features] [--wrappers <anchor-dir>]
                    [--emit-attestation <path>] [--runner wsl|local|docker]
  lean-solana prove <crate-dir> --spec no-panic=<rust::path>[,...] [...]
                    [--seal <crate::pattern>]... [--assume-returns <rust::path>[,...]]
                    [--model <rust::path>=<model fn>]... [--allow-host-tests]
  lean-solana prove scaffold <crate-dir> --fn <rust::path> [--out <spec.lean>]
  lean-solana prove <crate-dir> --spec-file <spec.lean> --spec author.<op>=<rust::path>[,...] [--proofs <dir>] [...]
  lean-solana prove doctor
  lean-solana prove setup [--runner wsl|local|docker] [--image <ref>]
  lean-solana audit-annotations <dir> [--json]`;

export function parseArgs(argv) {
  const o = { positional: [], features: [], seal: [], assumeReturns: [], models: [] };
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    const next = () => { if (i + 1 >= argv.length || argv[i + 1].startsWith('--')) throw new Error(`${a} needs a value`); return argv[++i]; };
    if (a === '--json') o.json = true;
    else if (a === '--no-default-features') o.noDefaultFeatures = true;
    else if (a === '--spec') o.spec = next();
    else if (a === '--proofs') o.proofs = next();
    else if (a === '--spec-file') o.specFile = next();
    else if (a === '--features') o.features.push(next());
    else if (a === '--seal') o.seal.push(next());
    else if (a === '--assume-returns') o.assumeReturns.push(...next().split(',').map((x) => x.trim()).filter(Boolean));
    else if (a === '--model') o.models.push(next());
    else if (a === '--allow-host-tests') o.allowHostTests = true;
    else if (a === '--wrappers') o.wrappers = next();
    else if (a === '--emit-attestation') o.emitAttestation = next();
    else if (a === '--runner') o.runner = next();
    else if (a === '--image') o.image = next();
    else if (a === '--fn') o.fn = next();
    else if (a === '--out') o.out = next();
    else if (a === '-h' || a === '--help') o.help = true;
    else if (a.startsWith('-')) throw new Error(`unknown option ${a}`);
    else o.positional.push(a);
  }
  return o;
}

const secs = (ms) => (ms === null ? '-' : `${(ms / 1000).toFixed(1)}s`);

export function human(receipt) {
  const lines = receipt.obligations.map((o) => `${o.status.padEnd(13)} ${o.spec.padEnd(22)} ${o.function}${o.status === 'proven' && o.allocates ? `\n    assumes these allocations succeed: ${o.allocates.join(', ')}` : ''}${o.counterexample ? `\n    ${o.counterexample.summary}` : ''}${o.reason ? `\n${o.reason.split('\n').filter((l) => l.startsWith('⊢') || l.startsWith(' ') || l.startsWith('not certified') || l.startsWith('the theorem')).slice(0, 8).map((l) => `    ${l}`).join('\n')}` : ''}`);
  for (const e of receipt.coverage.wrapperLintErrors) lines.push(`wrapper lint: ${e}`);
  const v = receipt.verification;
  const kr = v.kernelReplay;
  lines.push(`axioms: ${v.axioms.join(', ') || 'none'}; sorry: ${v.sorryCount}; custom axioms: ${v.customAxiomCount}; lake exit ${v.lakeBuildExitCode}; runner ${receipt.runner}`);
  lines.push(`kernel replay: ${kr ? `${kr.ok ? 'passed' : `failed (exit ${kr.exitCode})`}, ${kr.tool} over ${kr.modules.length} modules` : 'not run'}`);
  const t = receipt.timings;
  lines.push(`timings: translate ${secs(t.translateMs)}, aeneas ${secs(t.aeneasMs)}, lake ${secs(t.lakeMs)}, audit ${secs(t.auditMs)}, replay ${secs(t.replayMs)}, total ${secs(t.totalMs)}`);
  if (receipt.customSpec) lines.push(`author spec ${receipt.customSpec.file} sha256 ${receipt.customSpec.sha256.slice(0, 12)}: what was proved is what that file states (not a Lean Directory spec)`);
  const a = receipt.assumptions;
  if (a) {
    if (a.sealed.length) lines.push(`sealed (not translated): ${a.sealed.length} functions`);
    for (const c of a.contracts) lines.push(`stated contract, not proven: ${c.function} returns on every input`);
    for (const m of a.models) lines.push(`tested model, not proven: ${m.function} through ${m.model} (tests: ${m.tests.join(', ')})`);
  }
  const given = a && (a.contracts.length || a.models.length) ? `, given ${a.contracts.length} stated contract${a.contracts.length === 1 ? '' : 's'} and ${a.models.length} tested model${a.models.length === 1 ? '' : 's'}` : '';
  lines.push(receipt.ok ? `all obligations proven${given}` : 'not proven');
  return lines.join('\n');
}

export async function main(argv = process.argv.slice(2)) {
  let o;
  try { o = parseArgs(argv); } catch (e) { console.error(`${e.message}\n${USAGE}`); return 1; }
  if (o.help) { console.log(USAGE); return 0; }
  const [cmd, arg] = o.positional;
  if (cmd === 'doctor') { const d = doctor(); console.log(d.text); return d.exitCode; }
  if (cmd === 'setup') return setup({ runner: o.runner, image: o.image });
  if (cmd === 'scaffold') {
    if (!arg || !o.fn) { console.error(USAGE); return 1; }
    try {
      const r = scaffold(arg, o.fn, { out: o.out });
      console.log([`wrote ${r.file}`,
        `as written it proves only that ${o.fn} returns on every input; replace each True with what it must do, then run:`,
        `  ${r.command}`, ...(r.generic ? ['note: generic functions may need explicit type arguments in the statement'] : [])].join('\n'));
      return 0;
    } catch (e) { console.error(`prove scaffold: ${e.message}`); return 1; }
  }
  if (cmd === 'audit-annotations') {
    if (!arg) { console.error(USAGE); return 1; }
    const r = auditAnnotations(arg, DEFAULT_LEAN_DIRS);
    console.log(o.json ? JSON.stringify(r, null, 2)
      : [`${r.annotationCount} annotations, ${r.unique} unique theorems`, ...r.unresolved.map((u) => `unresolved ${u.file}:${u.line} ${u.fqn}`)].join('\n'));
    return r.ok ? 0 : 1;
  }
  if (!cmd || !o.spec) { console.error(USAGE); return 1; }
  const r = proveProgram(cmd, { spec: o.spec, features: o.features, noDefaultFeatures: o.noDefaultFeatures, proofs: o.proofs,
    runner: o.runner, wrappers: o.wrappers, emitAttestation: o.emitAttestation, specFile: o.specFile, seal: o.seal, assumeReturns: o.assumeReturns, models: o.models, allowHostTests: o.allowHostTests });
  if (r.error) { console.error(`prove: ${r.error}`); return r.exitCode; }
  console.log(o.json ? JSON.stringify(r.receipt, null, 2) : human(r.receipt));
  return r.exitCode;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  process.exitCode = await main();
}
