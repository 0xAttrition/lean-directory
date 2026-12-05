// `lean-solana prove scaffold <crate> --fn <rust::path>`: write a starting author spec for one function.
// It reads the Rust signature only (no toolchain), so names follow Aeneas's rules: the crate module is the
// package name in CamelCase, the Lean path is the crate name then the Rust path. As written the spec only says
// the function returns on every input; the author replaces each `True` with what the result must be.
import fs from 'node:fs';
import path from 'node:path';
import { lintCustomSpec } from './bridge.mjs';
import { discoverCrate } from './discover.mjs';

const RUST_PATH = /^[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*$/;
// Rust argument names that are Lean keywords get a trailing underscore in the spec.
const LEAN_KEYWORDS = new Set(['at', 'by', 'do', 'end', 'from', 'fun', 'have', 'if', 'then', 'else', 'in', 'let', 'match', 'with', 'show',
  'where', 'open', 'namespace', 'section', 'structure', 'class', 'deriving', 'theorem', 'def', 'example', 'calc', 'suffices', 'obtain',
  'variable', 'universe', 'mutual', 'local', 'private', 'protected', 'noncomputable', 'abbrev', 'inductive', 'forall', 'Type', 'Prop', 'Sort']);

/** `claim_example` / `vault-specs-core` -> `ClaimExample` / `VaultSpecsCore`, the module Aeneas writes. */
export const crateModuleName = (name) => name.split(/[-_]/).filter(Boolean).map((p) => p[0].toUpperCase() + p.slice(1)).join('');

/** Split `a: A, b: Vec<(u8, u8)>` at top-level commas. */
function topLevelSplit(text) {
  const parts = [];
  let depth = 0;
  let cur = '';
  for (const ch of text) {
    if ('(<['.includes(ch)) depth++;
    else if (')>]'.includes(ch)) depth--;
    if (ch === ',' && depth === 0) { parts.push(cur); cur = ''; } else cur += ch;
  }
  if (cur.trim()) parts.push(cur);
  return parts.map((p) => p.trim()).filter(Boolean);
}

/** Find `fn <name>(...) -> R` in the crate's sources. Returns { file, params: [{name, type}], ret, generic }. */
export function findSignature(srcFiles, fnPath, { ns = '' } = {}) {
  const segs = fnPath.split('::');
  const name = segs.at(-1);
  const mods = segs.slice(0, -1);
  const re = new RegExp(`\\bfn\\s+${name}\\s*(<[^(]*>)?\\s*\\(`, 'g');
  const hits = [];
  for (const { rel, text } of srcFiles) {
    for (const m of text.matchAll(re)) {
      let depth = 1;
      let j = m.index + m[0].length;
      const start = j;
      for (; j < text.length && depth; j++) {
        if (text[j] === '(') depth++;
        else if (text[j] === ')') depth--;
      }
      const after = text.slice(j).match(/^\s*(?:->\s*([^{;]*?))?\s*(?:where\b[^{]*)?[{;]/);
      hits.push({ rel, params: text.slice(start, j - 1), ret: after?.[1]?.trim() ?? '()', generic: Boolean(m[1]) });
    }
  }
  if (!hits.length) throw new Error(`no fn ${name} found under src/`);
  // Several functions share the name: keep the one whose file matches the module path (src/escrow.rs, src/escrow/mod.rs).
  const fileOf = (h) => h.rel.replace(/\\/g, '/').replace(/^src\//, '').replace(/(\/mod|\/lib|^lib|^main)?\.rs$/, '');
  const best = hits.length === 1 ? hits : hits.filter((h) => fileOf(h) === mods.join('/'));
  if (best.length !== 1) throw new Error(`found ${hits.length} functions named ${name} (${hits.map((h) => h.rel).join(', ')}); pass the full module path`);
  const h = best[0];
  const params = topLevelSplit(h.params).map((p) => {
    const colon = p.indexOf(':');
    if (/^&?\s*(mut\s+)?self\b/.test(p) || colon < 0) throw new Error(`${fnPath} is a method (takes self); scaffold supports free functions`);
    const pat = p.slice(0, colon).replace(/^mut\s+/, '').trim();
    if (!/^[A-Za-z_][A-Za-z0-9_]*$/.test(pat)) throw new Error(`argument pattern "${pat}" is not a plain name; name each argument`);
    // An argument named like the crate namespace would shadow the function path in the statement.
    return { name: LEAN_KEYWORDS.has(pat) || pat === ns ? `${pat}_` : pat, type: p.slice(colon + 1).trim() };
  });
  return { file: h.rel, params, ret: h.ret, generic: h.generic };
}

/** The spec file text for one function. */
export function scaffoldText({ crateName, fnPath, sig }) {
  const op = fnPath.split('::').at(-1).toLowerCase();
  const module = crateModuleName(crateName);
  const fq = `${crateName.replace(/-/g, '_')}.${fnPath.split('::').join('.')}`;
  const args = sig.params.map((p) => p.name);
  const call = [fq, ...args].join(' ');
  const binders = args.length ? `∀ ${args.join(' ')}, ` : '';
  const isResult = /^(core::result::|std::result::)?Result\s*</.test(sig.ret);
  const isOption = /^(core::option::|std::option::)?Option\s*</.test(sig.ret);
  const post = isResult
    ? ['⦃ r => match r with', '      -- When it returns Ok v: replace True with what must hold of v and the inputs.', '      | .Ok v => True',
      '      -- When it returns Err: replace True with the cases in which it must fail.', '      | .Err _ => True ⦄']
    : isOption
      ? ['⦃ r => match r with', '      -- When it returns Some v: replace True with what must hold of v and the inputs.', '      | some v => True',
        '      -- When it returns None: replace True with the cases in which it must return None.', '      | none => True ⦄']
      : ['⦃ r =>', '      -- r is the value it returns: replace True with what must hold of it.', '      True ⦄'];
  const rust = `fn ${fnPath.split('::').at(-1)}(${sig.params.map((p) => `${p.name}: ${p.type}`).join(', ')})${sig.ret === '()' ? '' : ` -> ${sig.ret}`}`;
  return {
    op,
    text: [
      `/- Spec for ${fnPath}, started by lean-solana prove scaffold.`,
      `Rust: ${rust}`,
      'As written it says only that the function returns on every input (no panic: no overflow that panics, out-of-bounds access or unwrap of None).',
      'Make it say what the function does: replace each True below. A u64 x is a scalar; write x.val for its value.',
      'Struct fields keep their Rust names (e.amount), bool fields are Lean Bool, a [u8; 32] key is an Array of U8. -/',
      `import ${module}.Funs`,
      'open Aeneas Aeneas.Std Aeneas.Std.WP Result',
      '',
      'namespace CustomSpec',
      '',
      `def ${op.replace(/-/g, '_')}_spec : Prop :=`,
      `  ${binders}${call} ${post[0]}`,
      ...post.slice(1),
      '',
      'end CustomSpec',
      '',
    ].join('\n'),
  };
}

/** Write the spec file. Returns { file, command } or throws. Never overwrites an existing file. */
export function scaffold(crateDir, fnPath, { out } = {}) {
  if (!fnPath || !RUST_PATH.test(fnPath)) throw new Error('--fn needs a Rust path, for example --fn escrow::claim');
  const crate = discoverCrate(crateDir);
  const srcDir = path.join(crate.root, 'src');
  const srcFiles = [];
  const walk = (d) => {
    for (const e of fs.readdirSync(d, { withFileTypes: true })) {
      const p = path.join(d, e.name);
      if (e.isDirectory()) walk(p);
      else if (e.isFile() && e.name.endsWith('.rs')) srcFiles.push({ rel: path.relative(crate.root, p), text: fs.readFileSync(p, 'utf8') });
    }
  };
  walk(srcDir);
  const sig = findSignature(srcFiles, fnPath, { ns: crate.name.replace(/-/g, '_') });
  const { op, text } = scaffoldText({ crateName: crate.name, fnPath, sig });
  if (!/^[a-z0-9][a-z0-9_-]{0,40}$/.test(op)) throw new Error(`function name ${op} cannot be an author spec name (lowercase letters, digits, _ or -)`);
  const problems = lintCustomSpec(text);
  if (problems.length) throw new Error(`the spec for ${fnPath} would be refused by the spec lint:\n${problems.join('\n')}`);
  const file = path.resolve(out ?? `${op}_spec.lean`);
  // lstat sees a dangling symlink (existsSync follows it); 'wx' then refuses anything created in between.
  // On Windows 'wx' alone still writes through a dangling symlink.
  let present = true;
  try { fs.lstatSync(file); } catch (e) { if (e.code === 'ENOENT') present = false; else throw e; }
  if (present) throw new Error(`${file} already exists; delete it or pass --out <file>`);
  try { fs.writeFileSync(file, text, { flag: 'wx' }); } catch (e) {
    if (e.code === 'EEXIST') throw new Error(`${file} already exists; delete it or pass --out <file>`);
    throw e;
  }
  const command = `lean-solana prove ${crateDir} --spec-file ${path.relative(process.cwd(), file) || file} --spec author.${op}=${fnPath}`;
  return { file, command, generic: sig.generic };
}
