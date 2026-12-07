import { spawnSync } from 'node:child_process';
import { readdirSync, readFileSync, statSync, existsSync } from 'node:fs';
import { homedir } from 'node:os';
import { join, resolve, delimiter } from 'node:path';

const ROOT = resolve(import.meta.dirname, '..');
const ELAN_BIN = join(homedir(), '.elan', 'bin');
const ENV = {
  ...process.env,
  PATH: existsSync(ELAN_BIN) ? `${ELAN_BIN}${delimiter}${process.env.PATH}` : process.env.PATH,
};
const LAKE_BIN = process.platform === 'win32' && existsSync(join(ELAN_BIN, 'lake.exe'))
  ? join(ELAN_BIN, 'lake.exe')
  : 'lake';

function walkLean(dir, out = []) {
  if (!existsSync(dir)) return out;
  for (const name of readdirSync(dir)) {
    if (name === '.lake' || name === 'node_modules' || name === 'mutations') continue;
    const p = join(dir, name);
    const st = statSync(p);
    if (st.isDirectory()) walkLean(p, out);
    else if (name.endsWith('.lean')) out.push(p);
  }
  return out;
}

function run(cmd, args, cwd) {
  console.log(`\n==> [${cwd.replace(ROOT, '.')}] ${cmd} ${args.join(' ')}`);
  const r = spawnSync(cmd, args, { cwd, env: ENV, stdio: 'inherit' });
  if (r.error) throw r.error;
  if (r.status !== 0) {
    process.exitCode = r.status ?? 1;
    throw new Error(`Command failed: ${cmd} ${args.join(' ')} in ${cwd}`);
  }
}

const leanPkgs = [
  'packages/mint-proof',
  'packages/agent-guard',
  'packages/vault-specs',
  'packages/borsh-lean',
  'packages/svm-model',
  'packages/share-math',
  'packages/amm-math',
  'packages/qday-verdicts',
];

// Explicit test file paths: on Node 24, --test with a directory argument behaves differently.
const testFiles = (rel) =>
  readdirSync(join(ROOT, rel, 'test'))
    .filter((f) => f.endsWith('.test.mjs'))
    .sort()
    .map((f) => join('test', f));

// 1. Check zero `sorry` and zero custom `axiom` across all production .lean files
let totalLeanFiles = 0;
let totalTheorems = 0;
const perPkg = {};
for (const rel of leanPkgs) {
  const dir = join(ROOT, rel);
  let files = 0;
  let theorems = 0;
  for (const file of walkLean(dir)) {
    const src = readFileSync(file, 'utf8');
    // Strip line comments and block comments for checks
    const stripped = src.replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
    if (/\bsorry\b/.test(stripped)) {
      throw new Error(`FORBIDDEN 'sorry' found in ${file}`);
    }
    if (/^\s*axiom\b/m.test(stripped)) {
      throw new Error(`FORBIDDEN custom 'axiom' found in ${file}`);
    }
    files++;
    const matches = stripped.match(/^\s*(?:theorem|lemma)\s+/gm);
    theorems += matches ? matches.length : 0;
  }
  perPkg[rel] = { files, theorems };
  totalLeanFiles += files;
  totalTheorems += theorems;
}
console.log(`PASS sorry/axiom scan: ${totalLeanFiles} Lean files, ${totalTheorems} public proven theorems, 0 sorrys, 0 axioms.`);
for (const [rel, stats] of Object.entries(perPkg)) {
  console.log(`  - ${rel}: ${stats.files} Lean files, ${stats.theorems} theorems`);
}

// 2. Run `lake build` in every Lean 4 package
for (const rel of leanPkgs) {
  const dir = join(ROOT, rel);
  if (existsSync(join(dir, 'lakefile.lean')) || existsSync(join(dir, 'lakefile.toml'))) {
    run(LAKE_BIN, ['build'], dir);
  }
}

// 3. Run the vault-specs exploit mutation verifier (share-math, amm-math and mint-proof check theirs in their node tests)
const mutationRunner = join(ROOT, 'packages/vault-specs/bin/verify-mutations.mjs');
if (existsSync(mutationRunner)) {
  run(process.execPath, [mutationRunner], join(ROOT, 'packages/vault-specs'));
}

// 4. Run Node tests across all packages, the registry scripts and the workbench.
// prove's live pipeline tests stay off unless the caller sets LEANSVM_PROVE_LIVE=1.
for (const rel of [...leanPkgs, 'packages/prove', 'packages/mcp', 'packages/cli', 'scripts', 'apps/workbench']) {
  const dir = join(ROOT, rel);
  if (existsSync(join(dir, 'test'))) {
    run(process.execPath, ['--test', ...testFiles(rel)], dir);
  }
}

console.log(`\nALL PASS: Lean Directory (${totalLeanFiles} Lean files, ${totalTheorems} proven theorems, 0 sorrys, 0 custom axioms).`);
