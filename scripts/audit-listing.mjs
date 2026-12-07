// Kernel audit of a built Lean repository: every theorem in the modules `lake build` produced must rest on
// propext, Quot.sound and Classical.choice only (no sorryAx, no custom axiom, no native_decide).
// Usage: node scripts/audit-listing.mjs <builtRepoDir> [--out receipt.json]   |   ... target [base.json head.json]
// The repo must already be built. This writes one .lean file to a temp dir and runs the toolchain's lean on it.
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { homedir, tmpdir } from 'node:os';
import { delimiter, join, relative, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

export const ALLOWED = ['propext', 'Quot.sound', 'Classical.choice'];

const ident = (part) => (/^[A-Za-z_][A-Za-z0-9_']*$/.test(part) ? part : `«${part}»`);

/** Module names for every .olean under <repo>/.lake/build/lib/lean (what this package built, not its deps). */
export function builtModules(repo) {
  const base = join(repo, '.lake', 'build', 'lib', 'lean');
  const out = [];
  const walk = (dir) => {
    if (!existsSync(dir)) return;
    for (const name of readdirSync(dir).sort()) {
      const p = join(dir, name);
      if (statSync(p).isDirectory()) walk(p);
      else if (name.endsWith('.olean')) out.push(relative(base, p).replace(/\\/g, '/').replace(/\.olean$/, '').split('/').map(ident).join('.'));
    }
  };
  walk(base);
  return out;
}

export function auditSource(mods, counted = mods) {
  return [
    'import Lean',
    ...mods.map((m) => `import ${m}`),
    'open Lean Elab Command',
    `def ldAllowed : List Name := [${ALLOWED.map((a) => `\`\`${a}`).join(', ')}]`,
    `def ldMods : List Name := [${counted.map((m) => `\`${m}`).join(', ')}]`,
    'run_cmd liftTermElabM do',
    '  let env ← getEnv',
    '  let mut n := 0',
    '  let mut pub := 0',
    '  for (name, ci) in env.constants.map₁.toList do',
    '    unless ci matches .thmInfo _ do continue',
    '    let some idx := env.getModuleIdxFor? name | continue',
    '    unless ldMods.contains (env.header.moduleNames[idx.toNat]!) do continue',
    '    n := n + 1',
    '    unless name.isInternal do pub := pub + 1',
    '    for a in (← collectAxioms name) do',
    '      unless ldAllowed.contains a do logInfo m!"LDBAD {name} {a}"',
    '  logInfo m!"LDAUDIT theorems={n} named={pub}"',
    '',
  ].join('\n');
}

export function parseAudit(text) {
  const m = text.match(/LDAUDIT theorems=(\d+) named=(\d+)/);
  const bad = [...text.matchAll(/LDBAD (\S+) (\S+)/g)].map((x) => ({ theorem: x[1], axiom: x[2] }));
  return m ? { theorems: Number(m[1]), named: Number(m[2]), bad } : null;
}

/** Olean folders: this package's build plus each dependency's, so `lean` can import without running the lakefile. */
export function leanPath(repo) {
  const dirs = [join(repo, '.lake', 'build', 'lib', 'lean')];
  const pk = join(repo, '.lake', 'packages');
  if (existsSync(pk)) for (const d of readdirSync(pk).sort()) dirs.push(join(pk, d, '.lake', 'build', 'lib', 'lean'));
  return dirs.filter((d) => existsSync(d)).join(delimiter);
}

// Runs the toolchain's own `lean` on the built .olean files: no lakefile and none of the repo's code runs here.
// shortcut: .olean files are trusted as Lean wrote them; a hand-forged .olean needs lean4checker to catch, add it when listings carry a "built" badge.
export function audit(repo) {
  const mods = builtModules(repo);
  if (!mods.length) throw new Error(`no built modules under ${repo}/.lake/build/lib/lean: run lake build first`);
  const dir = mkdtempSync(join(tmpdir(), 'ld-audit-'));
  const lean = process.platform === 'win32' ? join(homedir(), '.elan', 'bin', 'lean.exe') : 'lean';
  const run = (imports, counted) => {
    const file = join(dir, 'Audit.lean');
    writeFileSync(file, auditSource(imports, counted));
    const r = spawnSync(lean, [file], { cwd: repo, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024, env: { ...process.env, LEAN_PATH: leanPath(repo) } });
    const out = `${r.stdout}\n${r.stderr}`;
    return { result: parseAudit(out), out, status: r.status };
  };
  const all = run(mods, mods);
  if (all.result) return { modules: mods.length, ...all.result, ok: all.result.bad.length === 0 };
  // Modules that can't be imported together (two executables each defining `main`): audit one at a time,
  // each counting only its own theorems, so nothing is counted twice.
  const sum = { theorems: 0, named: 0, bad: [] };
  for (const m of mods) {
    const one = run([m], [m]);
    if (!one.result) throw new Error(`audit of ${m} did not finish (exit ${one.status}):\n${one.out.slice(-4000)}`);
    sum.theorems += one.result.theorems; sum.named += one.result.named; sum.bad.push(...one.result.bad);
  }
  return { modules: mods.length, ...sum, ok: sum.bad.length === 0, perModule: true };
}

/** The package name a listing's lakeRequire block asks for, or null when it is not a [[require]] block. */
export const requireName = (lakeRequire) => lakeRequire?.match(/^name = "([^"]+)"/m)?.[1] ?? null;

/** What the lakefile and manifest at <dir> break for someone pasting the listing's lakeRequire. Empty means fine. */
export function checkLakefile(dir, name) {
  const errors = [];
  const read = (f) => (existsSync(join(dir, f)) ? readFileSync(join(dir, f), 'utf8') : null);
  const toml = read('lakefile.toml');
  const lean = read('lakefile.lean');
  if (!toml && !lean) return ['no lakefile.toml or lakefile.lean in the listed folder'];
  // A path dependency resolves only on the author's machine: a fresh clone fails with "package directory not found".
  const paths = [];
  for (const p of JSON.parse(read('lake-manifest.json') ?? '{}').packages ?? []) if (p.type === 'path') paths.push(p.name);
  if (toml) for (const m of toml.matchAll(/^\s*path\s*=\s*"([^"]*)"/gm)) paths.push(m[1]);
  if (lean) for (const m of lean.matchAll(/^\s*require\s+(\S+)\s+from\s+"/gm)) paths.push(m[1]);
  if (paths.length) errors.push(`path dependencies (${[...new Set(paths)].join(', ')}): require them from git with a pinned rev and commit lake-manifest.json`);
  const pkg = toml ? toml.split(/^\s*\[/m)[0].match(/^\s*name\s*=\s*"([^"]+)"/m)?.[1] : lean.match(/^\s*package\s+«?([^\s»]+)»?/m)?.[1];
  if (name && pkg && pkg !== name) errors.push(`install.lakeRequire name "${name}" must match the lakefile's package name "${pkg}"`);
  return errors;
}

/** Pure: the kernel-checks map with one passing receipt recorded under its slug, keys sorted. */
export function recordReceipt(checks, r, run) {
  if (!r.ok) throw new Error('the run did not pass the audit: nothing to record');
  if (!SAFE.slug.test(r.slug ?? '') || r.slug === 'manual') throw new Error('the receipt names no listing: dispatch with the slug input');
  if (!/^[0-9a-f]{40}$/.test(r.commit ?? '')) throw new Error('the receipt has no full commit');
  const next = { ...checks, [r.slug]: { commit: r.commit, toolchain: r.toolchain, checkedAt: r.checkedAt, modules: r.modules, theorems: r.theorems, named: r.named, ok: r.ok, axioms: r.allowed, run } };
  return Object.fromEntries(Object.keys(next).sort().map((k) => [k, next[k]]));
}

const SAFE = { slug: /^[a-z0-9]+(-[a-z0-9]+)*$/, repo: /^[A-Za-z0-9-]+\/[A-Za-z0-9._-]+$/, ref: /^[A-Za-z0-9._][A-Za-z0-9._\/-]*$/, subdir: /^([A-Za-z0-9._-]+(\/[A-Za-z0-9._-]+)*)?$/ };

/** The one entry a pull request adds or changes, as { slug, repo, ref, subdir }. Throws unless exactly one. */
export function listingTarget(base, head) {
  const before = new Map(base.map((e) => [e.slug, JSON.stringify(e)]));
  const changed = head.filter((e) => before.get(e.slug) !== JSON.stringify(e));
  if (changed.length !== 1) throw new Error(`expected one new or changed listing, found ${changed.length}: one tool per pull request`);
  const e = changed[0];
  const t = { slug: e.slug, repo: `${e.repository.owner}/${e.repository.repo}`, ref: e.version, subdir: e.install?.lakeRequire?.match(/^subDir = "([^"]*)"/m)?.[1] ?? '' };
  return { ...checkTarget(t), name: requireName(e.install?.lakeRequire) ?? '' };
}

export function checkTarget(t) {
  if (t.slug !== undefined && !SAFE.slug.test(t.slug)) throw new Error(`unsafe slug: ${JSON.stringify(t.slug)}`);
  for (const k of ['repo', 'ref', 'subdir']) if (!SAFE[k].test(t[k] ?? '') || (t[k] ?? '').includes('..')) throw new Error(`unsafe ${k}: ${JSON.stringify(t[k])}`);
  return t;
}

if (process.argv[1] && import.meta.url === pathToFileURL(process.argv[1]).href) {
  if (process.argv[2] === 'target') {
    // CI: prints GITHUB_OUTPUT lines for the entry to build. Dispatch passes REPO/REF/SUBDIR; a PR passes two files.
    const read = (p) => JSON.parse(readFileSync(p, 'utf8'));
    const t = process.argv[3] ? listingTarget(read(process.argv[3]), read(process.argv[4])) : checkTarget({ slug: process.env.SLUG || 'manual', repo: process.env.REPO, ref: process.env.REF, subdir: process.env.SUBDIR ?? '' });
    for (const [k, v] of Object.entries(t)) console.log(`${k}=${v}`);
  } else if (process.argv[2] === 'record') {
    // Local: node scripts/audit-listing.mjs record <run id> [owner/repo]. Folds a passing run's receipt into registry/kernel-checks.json.
    const [run, ghRepo = 'kaylum54/lean-directory'] = process.argv.slice(3);
    if (!/^\d+$/.test(run ?? '')) throw new Error('usage: record <run id> [owner/repo]');
    const dir = mkdtempSync(join(tmpdir(), 'ld-receipt-'));
    const dl = spawnSync('gh', ['run', 'download', run, '-R', ghRepo, '-n', 'receipt', '-D', dir], { encoding: 'utf8' });
    if (dl.status !== 0) throw new Error(`gh run download failed: ${dl.stderr}`);
    const file = new URL('../registry/kernel-checks.json', import.meta.url);
    const checks = recordReceipt(JSON.parse(readFileSync(file, 'utf8')), JSON.parse(readFileSync(join(dir, 'receipt.json'), 'utf8')), `https://github.com/${ghRepo}/actions/runs/${run}`);
    writeFileSync(file, JSON.stringify(checks, null, 2) + '\n');
    console.log('recorded; run npm run build:registry');
  } else if (process.argv[2] === 'lakefile') {
    // CI, before the build: node scripts/audit-listing.mjs lakefile <dir> [requireName]
    const errors = checkLakefile(resolve(process.argv[3]), process.argv[4] || null);
    console.log(errors.length ? errors.map((e) => `FAIL: ${e}`).join('\n') :'lakefile: no path dependencies, name matches');
    process.exitCode = errors.length ? 1 : 0;
  } else {
    const repo = resolve(process.argv[2] ?? '.');
    const outAt = process.argv.indexOf('--out');
    const res = audit(repo);
    const toolchain = existsSync(join(repo, 'lean-toolchain')) ? readFileSync(join(repo, 'lean-toolchain'), 'utf8').trim() : null;
    // CI's audit step sets SLUG, REPO and COMMIT, so `record` can fold the receipt into registry/kernel-checks.json.
    const receipt = { slug: process.env.SLUG ?? null, repo: process.env.REPO ?? null, commit: process.env.COMMIT ?? null, toolchain, ...res, allowed: ALLOWED, checkedAt: new Date().toISOString() };
    if (outAt > 0) writeFileSync(process.argv[outAt + 1], JSON.stringify(receipt, null, 2) + '\n');
    console.log(`${res.ok ? 'PASS' : 'FAIL'}: ${res.theorems} theorems (${res.named} named) in ${res.modules} modules, ${res.bad.length} on non-standard axioms`);
    for (const b of res.bad.slice(0, 50)) console.log(`  ${b.theorem} uses ${b.axiom}`);
    process.exitCode = res.ok ? 0 : 1;
  }
}
