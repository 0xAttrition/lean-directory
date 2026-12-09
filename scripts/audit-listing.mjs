// Kernel audit of a built Lean repository: every declaration in the modules `lake build` produced (theorems, defs,
// opaques, axioms, private ones) must rest on propext, Quot.sound and Classical.choice only (no sorryAx, no custom
// axiom, no native_decide); only theorems are counted. Dependencies' own modules are not audited or replayed here.
// Then the toolchain's leanchecker replays every module through the kernel, so a proof that skipped the kernel
// (set_option debug.skipKernelTC) fails even though collectAxioms reports it clean. [init] code is refused, except attribute setup (register_simp_attr,
// register_label_attr), whose initializer can only call the registrar with name literals.
// Usage: node scripts/audit-listing.mjs <builtRepoDir> [--out receipt.json]   |   ... target [base.json head.json]
// The repo must already be built. This feeds one .lean source to the toolchain's lean on stdin, then runs leanchecker.
import { spawnSync } from 'node:child_process';
import { randomBytes } from 'node:crypto';
import { existsSync, mkdtempSync, readdirSync, readFileSync, statSync, writeFileSync } from 'node:fs';
import { homedir, tmpdir } from 'node:os';
import { delimiter, join, relative, resolve } from 'node:path';
import { pathToFileURL } from 'node:url';
import { kernelReplay } from '../packages/prove/src/check-stage.mjs';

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

const NONCE = /^[0-9a-f]{32}$/;

/** The audit's Lean source. Every marker line carries `nonce`, which only this process knows, so a line printed by
 *  an imported module's [init] code cannot pass for the audit's own. */
export function auditSource(nonce, mods, counted = mods) {
  if (!NONCE.test(nonce)) throw new Error('auditSource needs a 32-hex nonce');
  return [
    'import Lean',
    ...mods.map((m) => `import ${m}`),
    'open Lean Elab Command',
    `def ldAllowed : List Name := [${ALLOWED.map((a) => `\`\`${a}`).join(', ')}]`,
    'def ldRegistrars : List Name := [``Lean.Meta.registerSimpAttr, ``Lean.Meta.Simp.registerSimprocAttr, ``Lean.registerLabelAttr]',
    'def ldHelpers : List Name := [``Lean.Name.mkNum, ``Lean.Name.anonymous, ``OfNat.ofNat, ``Nat, ``instOfNatNat, ``Option.none, ``IO.Ref, ``Lean.Meta.Simp.Simprocs]',
    `def ldMods : List Name := [${counted.map((m) => `\`${m}`).join(', ')}]`,
    'run_cmd liftTermElabM do',
    '  let env ← getEnv',
    '  let mut n : Nat := 0',
    '  let mut pub : Nat := 0',
    // per-module constNames: present on v4.36 and on nightlies where env.constants.map₁ is no longer a HashMap
    '  for i in [0:env.header.moduleNames.size] do',
    '   unless ldMods.contains env.header.moduleNames[i]! do continue',
    '   for name in env.header.moduleData[i]!.constNames do',
    '    let some ci := env.find? name | continue',
    // Attribute setup (register_simp_attr, register_label_attr) passes: its initializer calls one registrar with name
    // literals and nothing else, so no code of the listing's own runs. Every other [init] is refused.
    `    if (builtinInitAttr.getParam? env name).isSome then logInfo m!"LDINIT ${nonce} {name}"`,
    '    if let some fn := regularInitAttr.getParam? env name then',
    '      let uses := (((env.find? fn).bind (·.value?)).map (·.getUsedConstants)).getD #[]',
    '      if uses.any ldRegistrars.contains && uses.all (fun c => ldRegistrars.contains c || ldHelpers.contains c || (c.getPrefix == `Lean.Name && (c.toString.drop 10).startsWith "mkStr")) then',
    `        logInfo m!"LDATTR ${nonce} {name}"`,
    `      else logInfo m!"LDINIT ${nonce} {name}"`,
    // every declaration (defs, opaques, axioms, private ones), so an unused sorry or custom axiom is still caught
    '    for a in (← collectAxioms name) do',
    `      unless ldAllowed.contains a do logInfo m!"LDBAD ${nonce} {name} {a}"`,
    '    unless ci matches ConstantInfo.thmInfo _ do continue',
    '    n := n + 1',
    '    unless name.isInternal do pub := pub + 1',
    `  logInfo m!"LDAUDIT ${nonce} theorems={n} named={pub}"`,
    '',
  ].join('\n');
}

/** Reads only the marker lines that carry `nonce`; anything else (an [init] block's forgery included) is ignored. */
export function parseAudit(text, nonce) {
  if (!NONCE.test(nonce)) throw new Error('parseAudit needs a 32-hex nonce');
  const m = text.match(new RegExp(`LDAUDIT ${nonce} theorems=(\\d+) named=(\\d+)`));
  const bad = [...text.matchAll(new RegExp(`LDBAD ${nonce} (\\S+) (\\S+)`, 'g'))].map((x) => ({ theorem: x[1], axiom: x[2] }));
  const init = [...text.matchAll(new RegExp(`LDINIT ${nonce} (\\S+)`, 'g'))].map((x) => x[1]);
  const attrs = [...text.matchAll(new RegExp(`LDATTR ${nonce} (\\S+)`, 'g'))].map((x) => x[1]);
  return m ? { theorems: Number(m[1]), named: Number(m[2]), bad, init, attrs } : null;
}

/** Olean folders: this package's build plus each dependency's, so `lean` can import without running the lakefile. */
export function leanPath(repo) {
  const dirs = [join(repo, '.lake', 'build', 'lib', 'lean')];
  const pk = join(repo, '.lake', 'packages');
  if (existsSync(pk)) for (const d of readdirSync(pk).sort()) dirs.push(join(pk, d, '.lake', 'build', 'lib', 'lean'));
  return dirs.filter((d) => existsSync(d)).join(delimiter);
}

// Runs the toolchain's own `lean` and `leanchecker` on the built .olean files, never the lakefile. Importing the
// modules does run their [init] code (Lean runs initializers on import), so a listing's code CAN run here: that is
// why the source goes in on stdin with a fresh nonce no file on disk carries, and why [init] code other than attribute setup is refused.
// `spawn` is spawnSync; tests pass a fake.
export function audit(repo, spawn = spawnSync) {
  const mods = builtModules(repo);
  if (!mods.length) throw new Error(`no built modules under ${repo}/.lake/build/lib/lean: run lake build first`);
  const nonce = randomBytes(16).toString('hex');
  const bin = (tool) => (process.platform === 'win32' ? join(homedir(), '.elan', 'bin', `${tool}.exe`) : tool);
  const opts = { cwd: repo, encoding: 'utf8', maxBuffer: 64 * 1024 * 1024, env: { ...process.env, LEAN_PATH: leanPath(repo) } };
  const run = (imports, counted) => {
    const r = spawn(bin('lean'), ['--stdin'], { ...opts, input: auditSource(nonce, imports, counted) });
    const out = `${r.stdout ?? ''}\n${r.stderr ?? ''}${r.error ? `\n${r.error.message}` : ''}${r.signal ? `\nkilled by ${r.signal}` : ''}`;
    // A summary counts only from a run that finished cleanly: no exit code, signal or spawn error (ENOBUFS included).
    const clean = r.status === 0 && !r.signal && !r.error;
    return { result: clean ? parseAudit(out, nonce) : null, out, status: r.status };
  };
  let sum = run(mods, mods).result;
  if (!sum) {
    // The combined run failed, e.g. modules that can't be imported together (two executables each defining `main`): audit one at a time,
    // each counting only its own theorems, so nothing is counted twice.
    sum = { theorems: 0, named: 0, bad: [], init: [], attrs: [], perModule: true };
    for (const m of mods) {
      const one = run([m], [m]);
      if (!one.result) throw new Error(`audit of ${m} did not finish (exit ${one.status}):\n${one.out.slice(-4000)}`);
      sum.theorems += one.result.theorems; sum.named += one.result.named; sum.bad.push(...one.result.bad); sum.init.push(...one.result.init); sum.attrs.push(...one.result.attrs);
    }
  }
  // Same replay as prove's check stage, but leanchecker is called directly with LEAN_PATH: `lake env` would run the lakefile.
  const replay = kernelReplay((_cmd, args) => {
    const r = spawn(bin('leanchecker'), [args.at(-1)], opts);
    return { status: r.error ? 127 : r.status, out: `${r.stdout ?? ''}${r.stderr ?? ''}${r.error ? r.error.message : ''}${r.signal ? `killed by ${r.signal}` : ''}` };
  }, repo, mods, { lakeStatus: 0, auditRan: true });
  return { modules: mods.length, ...sum, replay, ok: sum.bad.length === 0 && sum.init.length === 0 && replay.ok };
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
  if (!/^[0-9a-f]{40}(?:[0-9a-f]{24})?$/.test(r.commit ?? '')) throw new Error('the receipt has no full commit');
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
    if (res.attrs.length) console.log(`  ${res.attrs.length} attribute setup declarations allowed (simp/label registrars only)`);
    for (const d of res.init.slice(0, 50)) console.log(`  ${d} is [init] code, which runs on import: refused`);
    if (!res.replay.ok) console.log(`  kernel replay (leanchecker) failed on ${res.replay.failedModule}, exit ${res.replay.exitCode}:\n${res.replay.log}`);
    process.exitCode = res.ok ? 0 : 1;
  }
}
