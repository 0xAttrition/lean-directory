// Static wrapper lint: which Anchor handlers call which logic-crate functions, and which handlers still
// do arithmetic themselves. Text-level: it reads `#[program]` modules and same-file helper functions.
import fs from 'node:fs';
import path from 'node:path';

const stripComments = (s) => s.replace(/\/\*[\s\S]*?\*\//g, '').replace(/\/\/[^\n]*/g, '');

/** Index just past the `}` matching the `{` at `open`. */
function closeBrace(s, open) {
  let depth = 0;
  for (let i = open; i < s.length; i++) {
    if (s[i] === '{') depth++;
    else if (s[i] === '}' && --depth === 0) return i + 1;
  }
  return s.length;
}

/** `fn name(...) ... { body }` occurrences in `s`: [{ name, body }]. */
function fns(s) {
  const out = [];
  for (const m of s.matchAll(/\bfn\s+(\w+)\s*(?:<[^>]*>)?\s*\(/g)) {
    const open = s.indexOf('{', m.index);
    if (open < 0) continue;
    const semi = s.indexOf(';', m.index);
    if (semi >= 0 && semi < open) continue; // trait method declaration without a body
    out.push({ name: m[1], body: s.slice(open + 1, closeBrace(s, open) - 1) });
  }
  return out;
}

// Arithmetic a handler should leave to the logic crate. Lamport movement is the handler's own job, so
// statements that touch `lamports` are exempt.
const ARITH = [/\b(checked|saturating|wrapping|overflowing)_(add|sub|mul|div|rem|pow)\b/, /[\w)\]]\s*(?:[+*/%]|-(?!>))=?\s*[\w(]/, /\b(pow|isqrt|div_ceil)\s*\(/];

// A statement that assigns to a field path (`ctx.accounts.vault.balance = 0`, `*v.x += 1`). `let` bindings
// and comparisons do not match.
const FIELD_WRITE = /^\**\s*[\w)\]]+(?:\s*\.\s*[\w)\]]+)*\s*\.\s*\w+\s*(?:[+\-*/%|&^]|<<|>>)?=(?!=)/;

/** Names of `pub fn`s whose preceding comment and attribute lines carry `// @lean-theorem`. */
function annotatedFns(src) {
  const out = new Set();
  let tagged = false;
  for (const line of src.split(/\r?\n/)) {
    const t = line.trim();
    const fn = /^pub\s+fn\s+(\w+)/.exec(t);
    if (fn) { if (tagged) out.add(fn[1]); tagged = false; } else if (t.startsWith('//') || t.startsWith('#[')) tagged ||= /@lean-theorem/.test(t);
    else tagged = false;
  }
  return out;
}

/**
 * Lint one Rust source. `core` is the logic crate name (e.g. `vault_specs_core`). A handler annotated with
 * `// @lean-theorem` must reach the logic crate through a same-file `apply_*` function, and no handler may
 * write an account field itself outside the `apply_*` call chain.
 * @returns {{ handler: string, calls: string[], annotated: boolean, apply: string[], writes: string[], inlineArithmeticFlagged: boolean, flagged: string[] }[]}
 */
export function lintSource(src, core) {
  const progAt = src.search(/#\[program\]/);
  const annotated = progAt < 0 ? new Set() : annotatedFns(src.slice(progAt));
  const s = stripComments(src);
  const aliases = new Map([[core, core]]);
  for (const m of s.matchAll(new RegExp(`\\buse\\s+(${core}(?:::\\w+)*)(?:\\s+as\\s+(\\w+))?\\s*;`, 'g'))) {
    aliases.set(m[2] ?? m[1].split('::').pop(), m[1]);
  }
  const local = new Map(fns(s).map((f) => [f.name, f.body]));
  const prog = /#\[program\]\s*pub\s+mod\s+(\w+)\s*\{/.exec(s);
  if (!prog) return [];
  const progBody = s.slice(prog.index, closeBrace(s, s.indexOf('{', prog.index)));
  const callRe = new RegExp(`\\b(${[...aliases.keys()].join('|')})((?:::\\w+)+)\\s*\\(`, 'g');
  const stmts = (b) => b.split(/;|\{|\}/).map((x) => x.trim()).filter(Boolean);
  return fns(progBody).map(({ name, body }) => {
    // Follow same-file helpers the handler calls (apply_*, to_core, ...), transitively. `outside` holds the
    // bodies reached without going through an apply_* function: account writes there are the handler's own.
    const seen = new Set([name]);
    const bodies = [{ body, outside: true }];
    const apply = [];
    for (let i = 0; i < bodies.length; i++) {
      for (const [, callee] of bodies[i].body.matchAll(/(?<![\w:.])(\w+)\s*\(/g)) {
        if (seen.has(callee) || !local.has(callee)) continue;
        seen.add(callee);
        const isApply = callee.startsWith('apply_');
        if (isApply) apply.push(callee);
        bodies.push({ body: local.get(callee), outside: bodies[i].outside && !isApply });
      }
    }
    const calls = new Set();
    const applyCalls = new Set();
    const flagged = [];
    const writes = [];
    for (const { body: b, outside } of bodies) {
      for (const m of b.matchAll(callRe)) (outside ? calls : applyCalls).add(`${aliases.get(m[1])}${m[2]}`);
      for (const stmt of stmts(b)) {
        if (/lamports/.test(stmt) || /\b(require|msg|assert)\w*!/.test(stmt)) continue;
        const clean = stmt.replace(/"[^"]*"/g, '""').replace(/->/g, ' ');
        if (ARITH.some((re) => re.test(clean))) flagged.push(stmt.replace(/\s+/g, ' ').slice(0, 120));
        if (outside && FIELD_WRITE.test(clean)) writes.push(stmt.replace(/\s+/g, ' ').slice(0, 120));
      }
    }
    const isAnnotated = annotated.has(name);
    // Unannotated handlers (initialize, ...) claim no theorem, so only their own body is held to the write rule.
    const ownWrites = stmts(body).filter((x) => !/lamports/.test(x) && FIELD_WRITE.test(x)).map((x) => x.replace(/\s+/g, ' ').slice(0, 120));
    return { handler: `${prog[1]}::${name}`, calls: [...new Set([...calls, ...applyCalls])].sort(), annotated: isAnnotated, apply: apply.sort(), applyCalls: [...applyCalls].sort(),
      writes: isAnnotated ? writes : ownWrites, inlineArithmeticFlagged: flagged.length > 0, flagged };
  });
}

function rsFiles(dir) {
  const out = [];
  for (const e of fs.readdirSync(dir, { withFileTypes: true })) {
    if (e.name === 'target' || e.name.startsWith('.')) continue;
    const p = path.join(dir, e.name);
    if (e.isDirectory()) out.push(...rsFiles(p));
    else if (e.name.endsWith('.rs')) out.push(p);
  }
  return out.sort();
}

/**
 * Lint every `.rs` file under `dir`. Errors: inline arithmetic, an annotated handler that reaches no
 * logic-crate function through an apply_* function, and account field writes outside the apply_* chain.
 */
export function lintWrappers(dir, core) {
  const links = rsFiles(dir).flatMap((f) => lintSource(fs.readFileSync(f, 'utf8'), core));
  const errors = links.flatMap((l) => [
    ...l.inlineArithmeticFlagged ? [`${l.handler} does arithmetic itself: ${l.flagged[0]}`] : [],
    ...l.annotated && !l.applyCalls.length ? [`${l.handler} is annotated with @lean-theorem but calls no ${core} function through an apply_* function`] : [],
    ...l.writes.map((w) => `${l.handler} writes account state outside an apply_* function: ${w}`),
  ]);
  return { links, errors };
}
