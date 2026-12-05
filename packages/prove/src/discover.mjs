// Find the logic crate, hash its sources, and stage a lib-only copy for Charon.
// The user's Cargo.toml is never edited: the crate-type override is written to the staged copy.
//
// One staging path: every staged crate keeps its path relative to a base directory, which is the Cargo
// workspace root when the crate is in a workspace, else the crate root. A crate with no workspace and no
// path dependencies stages exactly as it did before workspaces were supported (same files, same hash).
import crypto from 'node:crypto';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { lintCfg } from './cfg.mjs';

const SKIP = new Set(['target', '.git', 'node_modules']);

/**
 * Files under `root`, sorted. With `pkg`, the files of one Cargo package: a nested directory holding its own
 * Cargo.toml is another package (staged only if it is a dependency), and a symlink is refused.
 */
function walk(root, rel = '', pkg = false) {
  const out = [];
  for (const e of fs.readdirSync(path.join(root, rel), { withFileTypes: true })) {
    if (SKIP.has(e.name)) continue;
    const r = rel ? `${rel}/${e.name}` : e.name;
    if (pkg && e.isSymbolicLink()) throw new Error(`${path.join(root, r)} is a symlink; prove stages plain files only`);
    if (e.isDirectory()) {
      if (!pkg || !fs.existsSync(path.join(root, r, 'Cargo.toml'))) out.push(...walk(root, r, pkg));
    } else if (e.isFile()) out.push(r);
  }
  return out.sort();
}

/** Lines of one TOML table (`[name]`) up to the next table header. Enough for Cargo manifests. */
export function tomlSection(text, name) {
  const lines = text.split(/\r?\n/);
  const start = lines.findIndex((l) => l.trim() === `[${name}]`);
  if (start < 0) return null;
  const body = [];
  for (const l of lines.slice(start + 1)) {
    if (/^\s*\[/.test(l)) break;
    body.push(l);
  }
  return body;
}

const value = (lines, key) => {
  const l = (lines ?? []).find((x) => new RegExp(`^\\s*${key}\\s*=`).test(x));
  return l ? l.replace(/^[^=]*=\s*/, '').trim() : null;
};
const unquote = (s) => s.replace(/^["']|["']$/g, '');

/** Every table as { key, header, lines }: `key` is the header with brackets, spaces and quotes removed ('' before the first). */
function tables(text) {
  const out = [{ key: '', header: null, lines: [] }];
  for (const l of text.split(/\r?\n/)) {
    const h = /^\s*\[\[?([^\]]*)\]\]?/.exec(l);
    if (h) out.push({ key: h[1].replace(/[\s"']/g, ''), header: l, lines: [] });
    else out.at(-1).lines.push(l);
  }
  return out;
}

const isFile = (f) => { try { return fs.statSync(f).isFile(); } catch { return false; } };
const live = (l) =>l.trim() && !l.trim().startsWith('#');

/**
 * Path-relevant facts of every dependency entry in a dependency table: { name, path, workspace, optional }.
 * shortcut: a line scan, exact for Cargo's one-line inline tables; a multi-line inline table (TOML 1.1) is
 * refused rather than read. Upgrade to a TOML parser if real manifests need it.
 */
function depEntries({ key, lines }, where) {
  const sub = /^(?:workspace\.)?(?:dev-|build-|dev_|build_)?dependencies\.(.+)$/.exec(key);
  const raw = sub ? [[sub[1], lines.filter(live).join('\n')]]
    : lines.filter(live).map((l) => {
      const m = /^\s*("[^"]+"|'[^']+'|[\w-]+)\s*(?:\.\s*([\w-]+))?\s*=\s*(.*)$/.exec(l);
      if (!m) throw new Error(`${where}: [${key}] line prove cannot read: ${l.trim()}`);
      if (m[3].includes('{') && !m[3].includes('}')) throw new Error(`${where}: [${key}] multi-line inline tables are not supported: ${l.trim()}`);
      return [unquote(m[1]), m[2] ? `${m[2]} = ${m[3]}` : m[3]];
    });
  return raw.map(([name, t]) => ({
    name,
    path: /\bpath\s*=\s*["']([^"']*)["']/.exec(t)?.[1] ?? null,
    workspace: /\bworkspace\s*=\s*true\b/.test(t),
    optional: /\boptional\s*=\s*true\b/.test(t),
  }));
}

/**
 * Refusals for one staged manifest, then its path dependencies as absolute directories. `wsDeps` maps a
 * `[workspace.dependencies]` name to its absolute path (or null for a registry entry).
 */
function manifestDeps(text, dir, where, { target, wsDeps }) {
  const deps = [];
  // Fail closed on TOML the line scan could misplace: a multi-line string can hold a fake table header.
  if (/"""|'''/.test(text)) throw new Error(`${where}: multi-line strings are refused in a staged manifest (prove reads manifests line by line)`);
  for (const t of tables(text)) {
    if (/^target(\.|$)/.test(t.key)) {
      throw new Error(`${where}: [${t.key}] is refused: target-specific tables can give the deployed build different dependencies from the proof build`);
    }
    if (/^(patch|replace)(\.|$)/.test(t.key) && t.lines.some((l) => live(l) && /\bpath\s*=/.test(l))) {
      throw new Error(`${where}: [${t.key}] has a path entry; path patches and replacements are refused`);
    }
    if (!target && /^features(\.|$)/.test(t.key) && t.lines.some((l) => live(l) && !(t.key === 'features' && /^\s*default\s*=\s*\[\s*\]\s*(#.*)?$/.test(l)))) {
      throw new Error(`${where}: [features] is refused in a path dependency: the deployed program could enable a feature of it that the proof build does not`);
    }
    // Nothing is allowed before the first header. `cargo-features` turns on unstable Cargo features (such as
    // profile-rustflags) that can change how the deployed build compiles; anything else there (`features.x = []`,
    // `dependencies = { ... }`, `lib.path = ...`) is a table the scan would not see under its own header.
    if (t.header === null) {
      const bad = t.lines.find((l) => live(l) && !/^\s*cargo-features\s*=\s*\[\s*\]\s*(#.*)?$/.test(l)); // an empty list enables nothing
      if (bad &&/^\s*cargo-features\s*=/.test(bad)) throw new Error(`${where}: cargo-features is refused: unstable Cargo features can make the deployed build compile differently from the proof build`);
      if (bad) throw new Error(`${where}: top-level key refused: ${bad.trim()} (write it under its [table] header)`);
    }
    // Charon builds the dev profile and cargo build-sbf builds release. Only settings that leave the compiled
    // code's behaviour alone pass, plus overflow checks and debug assertions turned on (as the dev profile has them).
    if (/^profile(\.|$)/.test(t.key)) {
      const bad = t.lines.find((l) => {
        if (!live(l)) return false;
        const m = /^\s*(?:[\w-]+\s*\.\s*)*([\w-]+)\s*=\s*([^{#]*?)\s*(#.*)?$/.exec(l);
        if (!m) return true;
        if (['overflow-checks', 'debug-assertions'].includes(m[1])) return m[2] !== 'true';
        return !['opt-level', 'lto', 'codegen-units', 'incremental', 'strip', 'debug', 'split-debuginfo'].includes(m[1]);
      });
      if (bad) throw new Error(`${where}: [${t.key}] ${bad.trim()} is refused: the proof build (dev profile) and the deployed build (release profile) must compile the same checks; only overflow-checks = true, debug-assertions = true, opt-level, lto, codegen-units, incremental, strip, debug and split-debuginfo are accepted`);
    }
    // A quoted key (`"optional" = true`, `x = { "features" = ... }`) would hide a name from the scan.
    const quoted = t.lines.find((l) => live(l) && /(^|[{,])\s*(?:[\w-]+\s*\.\s*)*("[^"]*"|'[^']*')\s*[.=]/.test(l));
    if (quoted) throw new Error(`${where}: [${t.key}] quoted keys are refused in a staged manifest: ${quoted.trim()}`);
    // Compiler entry points must be .rs files under src/, so the cfg scan below sees the source the build reads.
    if (/^(lib|bin|example|test|bench)$/.test(t.key)) {
      const p = t.lines.find((l) => /^\s*path\s*=/.test(l));
      if (p && !/^\s*path\s*=\s*(["'])src\/(?![^"']*\.\.)[\w/.-]*\.rs\1\s*(#.*)?$/.test(p)) {
        throw new Error(`${where}: [${t.key}] ${p.trim()} is refused: entry points must be .rs files under src/`);
      }
    }
    if (!/^(dev-|build-|dev_|build_)?dependencies(\.|$)/.test(t.key)) continue;
    const dev = /^dev[-_]/.test(t.key);
    for (const d of depEntries(t, where)) {
      // An optional dependency is an implicit feature, path or registry alike.
      if (!target && d.optional) throw new Error(`${where}: optional dependency ${d.name} is refused in a path dependency (it is a feature the proof build cannot pin)`);
      const p = d.path !== null ? path.resolve(dir, d.path) : d.workspace ? wsDeps.get(d.name) : null;
      if (d.workspace && d.path === null && wsDeps.get(d.name) === undefined) throw new Error(`${where}: ${d.name}.workspace = true but [workspace.dependencies] has no ${d.name}`);
      if (!p) continue;
      if (dev) throw new Error(`${where}: path dev-dependency ${d.name} is refused`);
      deps.push({ name: d.name, dir: p });
    }
  }
  return deps;
}

/** The workspace root Cargo would use for the crate at `root`, or null. Honours `package.workspace` and `exclude`. */
function findWorkspace(root, pkg) {
  const explicit = value(pkg, 'workspace');
  const dirs = [];
  if (explicit) dirs.push(path.resolve(root, unquote(explicit)));
  else for (let d = root; ; d = path.dirname(d)) { dirs.push(d); if (path.dirname(d) === d) break; }
  for (const d of dirs) {
    const mf = path.join(d, 'Cargo.toml');
    if (!fs.existsSync(mf)) continue;
    const raw = fs.readFileSync(mf);
    const text = raw.toString('utf8');
    const ws = tomlSection(text, 'workspace');
    if (!ws) continue;
    const rel = path.relative(d, root).split(path.sep).join('/');
    const excluded = (/exclude\s*=\s*\[([^\]]*)\]/.exec(ws.join('\n'))?.[1] ?? '').match(/["'][^"']*["']/g)?.map(unquote) ?? [];
    return excluded.some((x) => rel === x || rel.startsWith(`${x.replace(/\/$/, '')}/`)) ? null : { base: d, text, raw };
  }
  return null;
}

/** The staged workspace manifest: `members` set to the staged members, `default-members` and `exclude` dropped. */
function rewriteMembers(text, members) {
  let inWs = false;
  let skipping = false;
  const out = [];
  for (const l of text.split(/\r?\n/)) {
    if (skipping) { if (l.includes(']')) skipping = false; continue; }
    if (/^\s*\[/.test(l)) inWs = l.trim() === '[workspace]';
    const k = inWs && /^\s*(members|default-members|exclude)\s*=/.exec(l)?.[1];
    if (!k) { out.push(l); continue; }
    skipping = !l.slice(l.indexOf('=')).includes(']');
    if (k === 'members') out.push(`members = ${JSON.stringify(members)}`);
  }
  return out.join('\n');
}

/** A workspace root manifest whose own package is not staged: only the workspace, profile, patch and replace tables. */
const workspaceOnly = (text) => tables(text)
  .filter((t, i) => i === 0 || /^(workspace|profile|patch|replace)(\.|$)/.test(t.key))
  .map((t, i) => (i === 0 ? t.lines : [t.header, ...t.lines]).join('\n')).join('\n');

const NOT_SOURCE = /(^|\/)(Cargo\.toml|Cargo\.lock|[^/]+\.md|(README|LICEN[CS]E|NOTICE|COPYING|AUTHORS|CHANGELOG)([-._][^/]*)?)$/i;
const PLANTED =(f) => /\.(llbc|ullbc|lean|olean)$/i.test(f) || /(^|\/)\.cargo\//.test(f) || /(^|\/)rust-toolchain(\.toml)?$/.test(f);

/**
 * The target crate and every crate it reaches through path dependencies, staged relative to `base`.
 * @returns {{ root: string, name: string, files: string[], sourceSha256: string, manifest: string, base: string,
 *   targetRel: string, crates: { name: string, path: string }[], rewrites: Record<string, string> }}
 */
export function discoverCrate(dir) {
  const root = path.resolve(dir);
  const manifestPath = path.join(root, 'Cargo.toml');
  if (!fs.existsSync(manifestPath)) throw new Error(`no Cargo.toml in ${root}`);
  const manifest = fs.readFileSync(manifestPath, 'utf8');
  const pkg = tomlSection(manifest, 'package');
  if (!pkg) throw new Error(`${manifestPath} has no [package]; point prove at the logic crate, not a workspace root`);
  const name = (value(pkg, 'name') ?? '').replace(/^"|"$/g, '');
  if (!name) throw new Error(`${manifestPath}: [package] has no name`);

  const ws = findWorkspace(root, pkg);
  const base = fs.realpathSync(ws ? ws.base : root);
  const relOf = (d) => {
    const real = fs.realpathSync(d);
    const r = path.relative(base, real);
    if (r.startsWith('..') || path.isAbsolute(r)) throw new Error(`${d} is outside ${ws ? 'the workspace' : 'the crate'} (${base}); prove stages only crates inside ${ws ? 'the workspace root' : 'the crate directory (put sibling crates in one Cargo workspace)'}`);
    return r.split(path.sep).join('/') || '.';
  };
  const wsDeps = new Map();
  if (ws) {
    for (const t of tables(ws.text).filter((x) => /^workspace\.dependencies(\.|$)/.test(x.key))) {
      for (const d of depEntries(t, 'workspace Cargo.toml')) wsDeps.set(d.name, d.path === null ? null : path.resolve(base, d.path));
    }
    manifestDeps(workspaceOnly(ws.text), base, 'workspace Cargo.toml', { target: true, wsDeps }); // [patch]/[replace] refusals
  }

  // Breadth-first over path dependencies. Build scripts and proc macros (in any crate or dependency) are
  // refused later by the translate stage from `cargo metadata` over the resolved graph (runner.mjs buildTargets).
  const crates = [];
  const queue = [root];
  const seen = new Set();
  while (queue.length) {
    const d = queue.shift();
    const rel = relOf(d);
    if (seen.has(rel)) continue;
    seen.add(rel);
    const mf = path.join(base, rel, 'Cargo.toml');
    if (!fs.existsSync(mf)) throw new Error(`path dependency ${rel} has no Cargo.toml`);
    // Each manifest is read once: the bytes hashed are the bytes checked (the workspace root's from findWorkspace).
    const raw = ws && rel === '.' ? ws.raw : fs.readFileSync(mf);
    const text = raw.toString('utf8');
    const p = tomlSection(text, 'package');
    const n = unquote(value(p, 'name') ?? '');
    if (!n) throw new Error(`${rel}/Cargo.toml has no [package] name`);
    crates.push({ name: n, path: rel, text, raw });
    queue.push(...manifestDeps(text, path.join(base, rel), `${rel}/Cargo.toml`, { target: crates.length === 1, wsDeps }).map((x) => x.dir));
  }

  const at = (rel, f) => (rel === '.' ? f : `${rel}/${f}`);
  const owner = new Map(crates.flatMap((c) => walk(path.join(base, c.path), '', true).map((f) => [at(c.path, f), c.path])));
  const files = new Set(owner.keys());
  const rewrites = {};
  for (const c of crates) rewrites[at(c.path, 'Cargo.toml')] = forceLibManifest(c.text);
  if (ws) {
    const members = crates.map((c) => c.path).filter((r) => r !== '.').sort();
    const rootStaged = crates.some((c) => c.path === '.');
    rewrites['Cargo.toml'] = rootStaged ? forceLibManifest(rewriteMembers(ws.text, members)) : rewriteMembers(workspaceOnly(ws.text), members);
    files.add('Cargo.toml');
    if (fs.existsSync(path.join(base, 'Cargo.lock'))) files.add('Cargo.lock');
  }
  const sorted = [...files].sort();
  // A planted translation could stand in for the real one, so staged crates must hold source only. A cargo
  // config can set a rustc wrapper, linker or `--cfg` flags, and a rust-toolchain file can point rustup at a
  // crate-supplied cargo: both would make the proof build differ from the deployed one. The base is checked
  // even when its own files are not staged, because Cargo reads its config from there in the real build.
  const baseUnwalked = !crates.some((c) => c.path === '.');
  const planted = [...sorted.filter(PLANTED), ...(baseUnwalked ? ['.cargo', 'rust-toolchain', 'rust-toolchain.toml'].filter((f) => fs.existsSync(path.join(base, f))) : [])];
  if (planted.length) throw new Error(`${name} contains translation, Lean, cargo config or rust-toolchain files (${planted.slice(0, 3).join(', ')}); remove them`);
  // Cargo reads .cargo/config(.toml) from the directory it builds in and every parent, and rustup looks upward
  // for rust-toolchain(.toml) the same way. The proof build copies only the staged crates to a fresh directory,
  // so such a file anywhere in the workspace or above it changes only the deployed build. CARGO_HOME's config is
  // machine configuration, out of scope like RUSTFLAGS.
  const cargoHome = path.resolve(process.env.CARGO_HOME ?? path.join(os.homedir(), '.cargo'));
  const CONFIG = ['.cargo/config', '.cargo/config.toml', 'rust-toolchain', 'rust-toolchain.toml'];
  const around = ws ? walk(base).filter((f) => !files.has(f) && CONFIG.some((c) => f === c || f.endsWith(`/${c}`))).map((f) => path.join(base, f)) : [];
  for (let d = path.dirname(base); ; d = path.dirname(d)) {
    around.push(...CONFIG.map((c) => path.join(d, c)).filter((f) => path.dirname(f) !== cargoHome && isFile(f)));
    if (path.dirname(d) === d) break;
  }
  if (around.length) {
    throw new Error(`${around[0]} is refused: Cargo reads .cargo/config files from the build directory and every parent directory, and rustup reads rust-toolchain files the same way, so the deployed build could get flags, a toolchain or a rustc wrapper the proof build (a copy of the staged crates only) never sees; remove it or move the program out from under it${around.length > 1 ? ` (also: ${around.slice(1, 4).join(', ')})` : ''}`);
  }
  // Every staged file is read once here; these bytes are linted, hashed and staged (stageCrate writes them).
  const manifests = new Map(crates.map((c) => [at(c.path, 'Cargo.toml'), c.raw]));
  if (ws) manifests.set('Cargo.toml', ws.raw);
  const bytes = new Map(sorted.map((f) => [f, manifests.get(f) ?? fs.readFileSync(path.join(base, f))]));
  // Every staged file but manifests, the lock file and docs is scanned for cfg, whatever its extension; Rust
  // source also for build-environment macros, #[path] and include paths. include_str!/include_bytes! must
  // name a staged file of the same crate, so both builds read the same bytes.
  const cfg = sorted.filter((f) => !NOT_SOURCE.test(f)).flatMap((f) => {
    const crateDir = owner.get(f);
    const include = (p) => {
      if (/^([/\\]|[A-Za-z]:)/.test(p) || p.includes('\\')) return 'an absolute path reads a file outside the staged crate';
      const r = path.posix.normalize(path.posix.join(path.posix.dirname(f), p));
      if (r.startsWith('..') || (crateDir !== '.' && !r.startsWith(`${crateDir}/`))) return `${p} climbs out of the crate, to a file the proof build does not stage`;
      return files.has(r) ? null : `${p} is not a staged file of this crate`;
    };
    return lintCfg(bytes.get(f).toString('utf8'), { rust: f.endsWith('.rs'), include }).map((m) => `${f}:${m}`);
  });
  if (cfg.length) throw new Error(`source that can compile differently in the proof build and the deployed build is refused:\n${cfg.slice(0, 10).join('\n')}`);
  const targetRel = crates[0].path;
  return { root, name, files: sorted, bytes, sourceSha256: treeSha256(base, sorted, bytes), manifest: crates[0].text, base, targetRel,
    crates: crates.map(({ name: n, path: p }) => ({ name: n, path: p })), rewrites };
}

/** sha256 over `path\0content\0` for each file in path order; `bytes` (a Map) replaces reading from disk. */
export function treeSha256(root, files = walk(root), bytes = null) {
  const h = crypto.createHash('sha256');
  for (const f of files) {
    h.update(`${f}\0`);
    h.update(bytes ? bytes.get(f) : fs.readFileSync(path.join(root, f)));
    h.update('\0');
  }
  return h.digest('hex');
}

/** Manifest text with every `crate-type` under [lib] forced to `["lib"]` (Charon cannot link cdylib). */
export function forceLibManifest(manifest) {
  const lines = manifest.split(/\r?\n/);
  let inLib = false;
  return lines.map((l) => {
    if (/^\s*\[/.test(l)) inLib = l.trim() === '[lib]';
    return inLib && /^\s*crate-type\s*=/.test(l) ? 'crate-type = ["lib"]' : l;
  }).join('\n');
}

/**
 * Feature names as the logic crate sees them. `crate/feature` is resolved to `feature` when `crate` is
 * this crate (Cargo accepts both `-` and `_` spellings); a feature of any other crate is an error.
 */
export function resolveFeatures(list, crateName) {
  const norm = (s) => s.replace(/-/g, '_');
  const out = [];
  for (const raw of (list ?? []).flatMap((s) => s.split(/[\s,]+/)).filter(Boolean)) {
    const [owner, feat] = raw.includes('/') ? raw.split('/') : [null, raw];
    if (owner !== null && norm(owner) !== norm(crateName)) throw new Error(`feature "${raw}" belongs to another crate`);
    if (!/^[A-Za-z0-9_-]+$/.test(feat)) throw new Error(`bad feature name "${raw}"`);
    if (!out.includes(feat)) out.push(feat);
  }
  return out;
}

/**
 * Write the staged tree into `dest`: every file once, manifests in their rewritten form.
 * @returns {{ targetRel: string, stagedCrates: { name: string, path: string }[] }}
 */
export function stageCrate(crate, dest) {
  for (const f of crate.files) {
    const to = path.join(dest, f);
    fs.mkdirSync(path.dirname(to), { recursive: true });
    if (Object.hasOwn(crate.rewrites, f)) fs.writeFileSync(to, crate.rewrites[f]);
    else fs.writeFileSync(to, crate.bytes.get(f));
  }
  return { targetRel: crate.targetRel, stagedCrates: crate.crates };
}
