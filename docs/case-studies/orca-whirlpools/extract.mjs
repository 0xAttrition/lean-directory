// Rebuild crate/ from Orca Whirlpools' math at the last Apache-2.0 commit, with the only edits prove needs.
// Usage: node extract.mjs <dir holding programs/whirlpool/src/math/*.rs at UPSTREAM.json's commit>
import fs from 'node:fs';
import path from 'node:path';

const HERE = path.dirname(new URL(import.meta.url).pathname.replace(/^\/([A-Z]:)/, '$1'));
const src = process.argv[2];
if (!src) throw new Error('usage: node extract.mjs <math dir>');
const out = path.join(HERE, 'crate', 'src');
fs.mkdirSync(path.join(out, 'math'), { recursive: true });

const FILES = ['u256_math', 'bit_math', 'token_math', 'swap_math', 'tick_math', 'liquidity_math'];
const edits = {
  // Display is only used by tests and holds an unsafe from_utf8_unchecked.
  u256_math: (t) => t
    .replace(/use std::\{\s*cmp::Ordering,\s*fmt::\{Display, Formatter, Result as FmtResult\},\s*str::from_utf8_unchecked,\s*\};/, 'use std::cmp::Ordering;')
    .replace(/impl Display for U256Muldiv \{[\s\S]*?\n\}\n/, ''),
};
for (const f of FILES) {
  const t = fs.readFileSync(path.join(src, `${f}.rs`), 'utf8').replace(/\r\n/g, '\n');
  const e = (edits[f] ?? ((x) => x))(t);
  if (f === 'u256_math' && (e.includes('Display') || e.includes('unsafe'))) throw new Error('u256_math edit did not apply');
  fs.writeFileSync(path.join(out, 'math', `${f}.rs`), e);
}
// bn.rs (the uint crate's U256) is used by tests only, so it is left out.
fs.writeFileSync(path.join(out, 'math', 'mod.rs'), FILES.map((f) => `pub mod ${f};\n`).join('') + '\n' + FILES.map((f) => `pub use ${f}::*;\n`).join(''));
// The Anchor #[error_code] enum, as a plain enum with the variants the math uses.
const variants = ['DivideByZero', 'LiquidityOverflow', 'LiquidityTooHigh', 'LiquidityUnderflow', 'MulDivOverflow', 'MultiplicationOverflow',
  'MultiplicationShiftRightOverflow', 'NumberCastError', 'NumberDownCastError', 'SqrtPriceOutOfBounds', 'TokenMaxExceeded', 'TokenMinSubceeded'];
fs.writeFileSync(path.join(out, 'errors.rs'), `use std::num::TryFromIntError;\n\n#[derive(Debug, Clone, Copy, PartialEq, Eq)]\npub enum ErrorCode {\n${variants.map((v) => `    ${v},\n`).join('')}}\n\n`
  + '// As upstream errors.rs.\nimpl From<TryFromIntError> for ErrorCode {\n    fn from(_: TryFromIntError) -> Self {\n        ErrorCode::NumberCastError\n    }\n}\n');
fs.writeFileSync(path.join(out, 'lib.rs'), 'pub mod errors;\npub mod math;\n');
console.log(`wrote ${FILES.length} math files to ${out}`);
