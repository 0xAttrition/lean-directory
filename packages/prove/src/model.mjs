// --model orig=model: prove `orig` through a safe stand-in written in the same crate. The body of `orig` is
// replaced by a call to `model` in a copy that only the translator reads; the crate's own tests run on the
// original first, and a test named after the model must pass. That test is evidence, never proof.
import { maskRust } from './cfg.mjs';

const IDENT = /^[A-Za-z_][A-Za-z0-9_]*$/;
const RUST_PATH = /^[A-Za-z_][A-Za-z0-9_]*(::[A-Za-z_][A-Za-z0-9_]*)*$/;

/** `orig=model` into `{ function, model }`: `model` is a bare name beside `orig` (same impl or module). */
export function parseModelArg(arg) {
  const [fn, model, extra] = String(arg).split('=');
  if (extra !== undefined || !fn || !model) throw new Error(`--model needs <rust::path>=<name>, for example --model pubkey::Key::merklize=merklize_safe (got "${arg}")`);
  if (!RUST_PATH.test(fn)) throw new Error(`bad function path "${fn}"`);
  if (!IDENT.test(model)) throw new Error(`--model ${arg}: the model is a bare function name in the same impl or module`);
  if (model === fn.split('::').at(-1)) throw new Error(`--model ${arg}: a function cannot model itself`);
  return { function: fn, model };
}

/** Module file candidates for `orig`: path segments before the first type (capitalised) segment. */
export function moduleFiles(fnPath, srcRel = 'src') {
  const segs = fnPath.split('::').slice(0, -1);
  const t = segs.findIndex((s) => /^[A-Z]/.test(s));
  const mods = t < 0 ? segs : segs.slice(0, t);
  return mods.length ? [`${srcRel}/${mods.join('/')}.rs`, `${srcRel}/${mods.join('/')}/mod.rs`] : [`${srcRel}/lib.rs`];
}

/** Start of the item whose keyword is at `at`: after the previous `;`, `{` or `}` outside brackets (attributes included). */
function itemStart(masked, at) {
  let k = at - 1;
  for (let d = 0; k >= 0; k--) {
    const c = masked[k];
    if (c === ']' || c === ')') d++;
    else if (c === '[' || c === '(') d--;
    else if (!d && (c === ';' || c === '{' || c === '}')) break;
  }
  return k + 1;
}
const CFG = /#\s*!?\s*\[\s*cfg(_attr)?\b/;

/**
 * The block a position sits in: null at file level, else the `impl` block's open brace and self type. Anything
 * else (a module, a fn, a trait) is refused, as is a `#[cfg]` on the impl.
 */
function enclosing(masked, at, file, name) {
  const stack = [];
  for (let k = 0; k < at; k++) { if (masked[k] === '{') stack.push(k); else if (masked[k] === '}') stack.pop(); }
  if (!stack.length) return null;
  if (stack.length > 1) throw new Error(`${file}: fn ${name} is nested inside another block; --model needs a fn at file level or directly in an impl`);
  const open = stack[0];
  const header = masked.slice(itemStart(masked, open), open);
  const m = /\bimpl\b(?:\s*<[^{]*?>)?\s+(?:[^{]*?\bfor\s+)?(?:[\w:]*::)?(\w+)\s*(?:<[^{]*)?(?:\bwhere\b[^{]*)?$/.exec(header.trim());
  if (!m) throw new Error(`${file}: fn ${name} is not at file level or directly in an impl`);
  if (CFG.test(header)) throw new Error(`${file}: the impl holding fn ${name} is behind a #[cfg] attribute, so the tests and the translation can see different code`);
  return { open, type: m[1] };
}

/** The single definition `fn name` in `masked`: its parameter text and body span, or an error. */
function findFn(masked, name, file) {
  const hits = [...masked.matchAll(new RegExp(`\\bfn\\s+${name}\\b`, 'g'))];
  if (hits.length !== 1) throw new Error(`${file}: found ${hits.length} definitions of fn ${name}; --model needs exactly one`);
  if (CFG.test(masked.slice(itemStart(masked, hits[0].index), hits[0].index))) {
    throw new Error(`${file}: fn ${name} is behind a #[cfg] attribute, so the tests and the translation can see different code`);
  }
  const block = enclosing(masked, hits[0].index, file, name);
  let i = hits[0].index + hits[0][0].length;
  const open = masked.indexOf('(', i);
  let d = 0;
  for (i = open; i < masked.length; i++) { if (masked[i] === '(') d++; else if (masked[i] === ')' && --d === 0) break; }
  const params = masked.slice(open + 1, i);
  // The body is the first `{` after the parameters outside any bracket (return types and where clauses have none).
  d = 0;
  for (i++; i < masked.length; i++) {
    if ('([<'.includes(masked[i])) d++;
    else if (')]>'.includes(masked[i]) && masked[i - 1] !== '-') d--;
    else if (masked[i] === ';' && !d) throw new Error(`${file}: fn ${name} has no body`);
    else if (masked[i] === '{' && !d) break;
  }
  const bodyOpen = i;
  d = 0;
  for (; i < masked.length; i++) { if (masked[i] === '{') d++; else if (masked[i] === '}' && --d === 0) break; }
  return { params, bodyOpen, bodyClose: i, block };
}

/** Split at top-level commas. */
function args(params) {
  const out = [];
  let d = 0;
  let start = 0;
  for (let i = 0; i < params.length; i++) {
    if ('([<{'.includes(params[i])) d++;
    else if (')]>}'.includes(params[i]) && params[i - 1] !== '-') d--;
    else if (params[i] === ',' && !d) { out.push(params.slice(start, i)); start = i + 1; }
  }
  return [...out, params.slice(start)].map((p) => p.trim()).filter(Boolean);
}

/**
 * `src` (the text of `file`) with the body of `fnPath`'s function replaced by a call to `model`, which must be
 * defined once in the same file. Arguments are passed through by name.
 */
export function redirectBody(src, file, { function: fnPath, model }) {
  const masked = maskRust(src);
  if (masked === null) throw new Error(`${file}: could not lex the file to find fn ${fnPath.split('::').at(-1)}`);
  const name = fnPath.split('::').at(-1);
  const typeSeg = fnPath.split('::').at(-2) ?? '';
  const inType = /^[A-Z]/.test(typeSeg);
  const target = findFn(masked, name, file);
  const stand = findFn(masked, model, file);
  // The function must sit where its path says (in `impl Type` or at file level), and its model in the same block.
  if (inType ? target.block?.type !== typeSeg : target.block !== null) {
    throw new Error(`${file}: fn ${name} is not ${inType ? `in an impl of ${typeSeg}` : 'at file level'}; --model needs the function the path names`);
  }
  if (stand.block?.open !== target.block?.open) throw new Error(`${file}: the model ${model} is not in the same ${inType ? 'impl block' : 'scope'} as ${name}`);
  const { params, bodyOpen, bodyClose } = target;
  let self = false;
  const names = args(params).flatMap((p) => {
    if (/^(&\s*('\w+\s+)?)?(mut\s+)?self\b/.test(p)) { self = true; return []; }
    const pat = p.slice(0, p.indexOf(':')).replace(/^mut\s+/, '').trim();
    if (!IDENT.test(pat)) throw new Error(`${file}: argument "${p}" of fn ${name} is not a plain name; name each argument`);
    return [pat];
  });
  const call = `${self ? 'self.' : inType ? 'Self::' : ''}${model}(${names.join(', ')})`;
  return `${src.slice(0, bodyOpen)}{ ${call} }${src.slice(bodyClose + 1)}`;
}
