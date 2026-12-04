// Find the logic crate, hash its sources, and stage a lib-only copy for Charon.
// The user's Cargo.toml is never edited: the crate-type override is written to the staged copy.
import crypto from 'node:crypto';
import fs from 'node:fs';
import path from 'node:path';

const SKIP = new Set(['target', '.git', 'node_modules']);

function walk(root, rel = '') {
  const out = [];
  for (const e of fs.readdirSync(path.join(root, rel), { withFileTypes: true })) {
    if (SKIP.has(e.name)) continue;
    const r = rel ? `${rel}/${e.name}` : e.name;
    if (e.isDirectory()) out.push(...walk(root, r));
    else if (e.isFile()) out.push(r);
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

/**
 * @returns {{ root: string, name: string, files: string[], sourceSha256: string, manifest: string }}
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
  // Build scripts and proc macros (in this crate or any dependency) are refused by the translate stage from
  // `cargo metadata` over the resolved graph (runner.mjs buildTargets), not from manifest text.
  const files = walk(root);
  // A planted translation could stand in for the real one, so the crate must hold source only. A cargo
  // config can set a rustc wrapper or linker, and a rust-toolchain file can point rustup at a crate-supplied
  // cargo, both of which would run code during translation.
  const planted = files.filter((f) => /\.(llbc|ullbc|lean|olean)$/i.test(f) || /(^|\/)\.cargo\//.test(f)
    || /(^|\/)rust-toolchain(\.toml)?$/.test(f));
  if (planted.length) throw new Error(`${name} contains translation, Lean, cargo config or rust-toolchain files (${planted.slice(0, 3).join(', ')}); remove them`);
  return { root, name, files, sourceSha256: treeSha256(root, files), manifest };
}

/** sha256 over `path\0content\0` for each file in path order. */
export function treeSha256(root, files = walk(root)) {
  const h = crypto.createHash('sha256');
  for (const f of files) {
    h.update(`${f}\0`);
    h.update(fs.readFileSync(path.join(root, f)));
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

/** Copy the crate into `dest` with the lib-only manifest. */
export function stageCrate(crate, dest) {
  for (const f of crate.files) {
    const to = path.join(dest, f);
    fs.mkdirSync(path.dirname(to), { recursive: true });
    fs.copyFileSync(path.join(crate.root, f), to);
  }
  fs.writeFileSync(path.join(dest, 'Cargo.toml'), forceLibManifest(crate.manifest));
}
