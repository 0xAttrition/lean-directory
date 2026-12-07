// C7.1: refuse Rust source whose compiled code can differ between the proof build (Charon on the host) and
// the deployed build (cargo build-sbf). Raw-text scan: comments and strings are not stripped, because a
// lexing mistake would hide code from the scan (`"//"` in a string, `'"'` char literals). The cost is that a
// comment using the word `cfg` or `include` in another form is refused too; the message says so. The one
// lexer (testSpans) only decides which `#[cfg(test)]` module bodies the macro rules may skip, and fails closed.
//
// Allowed predicates: `feature = "..."` (features are pinned in the receipt), `test` (false in both builds),
// and `all`, `any`, `not` of those, except `test` anywhere under `not` (true in both builds, but kept out to
// match the published allowlist). Everything else (`target_*`, `unix`, `debug_assertions`, ...) is refused.

/** End index of one predicate starting at `i`, or -1 when it is not on the allowlist. */
function pred(s, i, underNot) {
  const w = /^\s*([A-Za-z_]\w*)/.exec(s.slice(i));
  if (!w) return -1;
  let j = i + w[0].length;
  if (w[1] === 'feature') {
    const v = /^\s*=\s*"[A-Za-z0-9_\-+.]*"/.exec(s.slice(j));
    return v ? j + v[0].length : -1;
  }
  if (w[1] === 'test') return underNot ? -1 : j;
  if (!['all', 'any', 'not'].includes(w[1])) return -1;
  const open = /^\s*\(/.exec(s.slice(j));
  if (!open) return -1;
  j += open[0].length;
  let n = 0;
  for (;;) {
    const close = /^\s*\)/.exec(s.slice(j));
    if (close) return w[1] === 'not' && n !== 1 ? -1 : j + close[0].length;
    if (n > 0) {
      const comma = /^\s*,/.exec(s.slice(j));
      if (!comma) return -1;
      j += comma[0].length;
      if (/^\s*\)/.test(s.slice(j))) continue; // trailing comma
    }
    j = pred(s, j, underNot || w[1] === 'not');
    if (j < 0) return -1;
    n++;
  }
}

/**
 * `src` with comments, strings and char literals blanked to spaces (newlines and offsets kept), or null when the
 * lexer cannot finish (unterminated literal or comment, unbalanced braces).
 */
export function maskRust(src) {
  const code = src.split('');
  const blank = (a, b) => { for (let k = a; k < b; k++) if (code[k] !== '\n') code[k] = ' '; };
  for (let i = 0; i < src.length;) {
    const tokenStart = !/\w/.test(src[i - 1] ?? ' ');
    if (src.startsWith('//', i)) {
      const e = src.indexOf('\n', i);
      const end = e < 0 ? src.length : e;
      blank(i, end); i = end; continue;
    }
    if (src.startsWith('/*', i)) {
      let depth = 0;
      let j = i;
      while (j < src.length) {
        if (src.startsWith('/*', j)) { depth++; j += 2; } else if (src.startsWith('*/', j)) { depth--; j += 2; if (!depth) break; } else j++;
      }
      if (depth) return null;
      blank(i, j); i = j; continue;
    }
    const raw = tokenStart && /^(?:br|cr|r)(#*)"/.exec(src.slice(i, i + 260));
    if (raw) {
      const close = `"${raw[1]}`;
      const e = src.indexOf(close, i + raw[0].length);
      if (e < 0) return null;
      blank(i, e + close.length); i = e + close.length; continue;
    }
    if (src[i] === '"' || (tokenStart && /^[bc]"/.test(src.slice(i, i + 2)))) {
      let j = src.indexOf('"', i) + 1;
      while (j < src.length && src[j] !== '"') j += src[j] === '\\' ? 2 : 1;
      if (j >= src.length) return null;
      blank(i, j + 1); i = j + 1; continue;
    }
    if (src[i] === "'") {
      // A char literal is one char or one escape between quotes; anything else is a lifetime or a label.
      const ch = /^'(?:\\(?:u\{[0-9a-fA-F_]+\}|x[0-9a-fA-F]{2}|.)|[^\\'\n])'/u.exec(src.slice(i, i + 16));
      if (ch) { blank(i, i + ch[0].length); i += ch[0].length; continue; }
    }
    i++;
  }
  const masked = code.join('');
  return masked.split('{').length === masked.split('}').length ? masked : null;
}

/**
 * Spans `[open, close]` of every `#[cfg(test)] mod name { ... }` body: code compiled in neither build. Comments,
 * strings and char literals are lexed here only to count braces. Fail closed: anything this lexer cannot finish
 * (unterminated literal or comment, unbalanced braces) gives no spans, so nothing is treated as test-only.
 */
function testSpans(src) {
  const masked = maskRust(src);
  if (masked === null) return [];
  // Only a file-level module counts: inside any bracket the text could be a macro's input or matcher, which
  // the macro can paste outside the module (`m!(#[cfg(test)] mod t { include_str!("/etc/x") })`).
  const depthAt = [];
  for (let j = 0, d = 0; j < masked.length; j++) { depthAt.push(d); if ('([{'.includes(masked[j])) d++; else if (')]}'.includes(masked[j])) d--; }
  const spans = [];
  for (const m of [...masked.matchAll(/#\s*\[\s*cfg\s*\(\s*test\s*\)\s*\](?:\s*#\s*\[[^\]]*\])*\s*(?:pub\s*(?:\([^)]*\))?\s*)?mod\s+(?:r#)?\w+\s*\{/g)].filter((x) => depthAt[x.index] === 0)) {
    const open = m.index + m[0].length - 1;
    for (let j = open, depth = 0; j < masked.length; j++) {
      if (masked[j] === '{') depth++;
      else if (masked[j] === '}' && --depth === 0) { spans.push([open, j]); break; }
    }
  }
  return spans;
}

/** Default rule for an `include_str!`/`include_bytes!` path when the caller does not know the crate layout. */
const relativeOnly = (p) => (/^([/\\]|[A-Za-z]:)/.test(p) || p.includes('\\') ? 'an absolute path reads a file outside the staged crate'
  : p.split('/').includes('..') ? 'a path with `..` may leave the staged crate' : null);

/**
 * Problems in one source file, as `line: message` strings, sorted by line. Every `cfg`, `cfg_attr` and `cfg!`
 * occurrence is read, nested ones included (`cfg_attr(feature = "a", cfg(unix))` is two occurrences); that is
 * the whole check for a file that is not Rust (`rust: false`). For Rust source also:
 * - `include` is refused as a word: `include!` loads source the scan never sees, and an alias needs the name.
 * - `env!`, `option_env!` and `file!` are refused as macro calls (the name followed by `!`, or by a comment that
 *   could sit before the `!`), in `use` statements (aliases), and any `$name!` macro call through a
 *   metavariable (`m!(env)`). `env` as an identifier is fine. `line!`, `column!` and `module_path!` are the same
 *   in both builds and stay allowed.
 * - `include_str!` and `include_bytes!` must take one literal path that `include(path)` accepts (returns null);
 *   the default refuses absolute paths and any `..`.
 * - `path = "..."` (`#[path]`, `cfg_attr(..., path = ...)`) is refused unless it is `let path = ...`.
 * Inside a `#[cfg(test)] mod` body (compiled in neither build) the macro and path rules are skipped.
 */
export function lintCfg(src, { rust = true, include = relativeOnly } = {}) {
  const out = [];
  const line = (i) => src.slice(0, i).split('\n').length;
  for (const m of src.matchAll(rust ? /\b(cfg_attr|cfg|include)\b/g : /\b(cfg_attr|cfg)\b/g)) {
    const at = m.index + m[0].length;
    if (m[1] === 'include') {
      out.push(`${line(m.index)}: \`include\` is refused (include! loads source prove does not scan; the word is refused anywhere, comments included)`);
      continue;
    }
    const open = /^\s*(!\s*)?\(/.exec(src.slice(at));
    if (!open || (m[1] === 'cfg_attr' && open[1])) {
      out.push(`${line(m.index)}: \`${m[1]}\` in a form prove cannot read (only ${m[1]}(...)${m[1] === 'cfg' ? ' and cfg!(...)' : ''}; comments included)`);
      continue;
    }
    const end = pred(src, at + open[0].length, false);
    const next = end < 0 ? null : /^\s*([),])/.exec(src.slice(end))?.[1];
    if (next !== (m[1] === 'cfg_attr' ? ',' : ')')) {
      out.push(`${line(m.index)}: disallowed ${m[1]} predicate: ${src.slice(m.index, m.index + 80).split('\n')[0]} (allowed: feature = "...", test, and all/any/not of those; not(test) is refused)`);
    }
  }
  if (!rust) return out;
  const spans = testSpans(src);
  const add = (i, msg) => { if (!spans.some(([a, b]) => i > a && i < b)) out.push(`${line(i)}: ${msg}`); };
  const BUILD = 'the value can differ between the proof build and the deployed build';
  for (const m of src.matchAll(/(?<![\w$])(?:r#)?(env|option_env|file)\s*(?:!|\/[/*])/g)) {
    add(m.index, `\`${m[1]}\` is refused (${m[1]}! reads the build environment or path: ${BUILD})`);
  }
  for (const m of src.matchAll(/(?:^|[;{}\]])\s*(?:pub\s*(?:\([^)]*\))?\s*)?use\b([^;]*)/gm)) {
    const hit = /\b(?:r#)?(env|option_env|file|include_str|include_bytes)\b/.exec(m[1]);
    if (hit) add(m.index + m[0].length - m[1].length, `\`use\` of \`${hit[1]}\` is refused (an alias would call the macro under a name the scan does not know)`);
  }
  for (const m of src.matchAll(/\$\w+\s*(?:!|\/[/*])/g)) {
    add(m.index, `\`${m[0].trim()}\` is refused (a macro called through a metavariable could be env!, file! or include!)`);
  }
  for (const m of src.matchAll(/\b(?:r#)?(include_str|include_bytes)\b/g)) {
    const call = /^\s*!\s*[([{]\s*"([^"\\]*)"\s*[)\]}]/.exec(src.slice(m.index + m[0].length));
    const why = call ? include(call[1]) : `only ${m[1]}!("relative/path") with one literal path is accepted`;
    if (why) add(m.index, `\`${m[1]}\` is refused (${why})`);
  }
  for (const m of src.matchAll(/(?<![\w.])path\s*(?:=(?!=)\s*(?:b?r#*"|"|[A-Za-z_]\w*\s*!|\/[/*])|\/[/*])/g)) {
    if (/\blet\s+(?:mut\s+)?$/.test(src.slice(Math.max(0, m.index - 12), m.index))) continue;
    add(m.index, '`path =` is refused (#[path] loads a module file prove does not scan; comments included)');
  }
  return out.sort((a, b) => parseInt(a, 10) - parseInt(b, 10));
}
