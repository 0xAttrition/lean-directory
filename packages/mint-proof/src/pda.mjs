/**
 * Zero-dependency Solana program-derived address (PDA) derivation.
 *
 * `findProgramAddress` mirrors `Pubkey::find_program_address`: for bump 255
 * down to 0 it hashes `seeds || [bump] || programId || "ProgramDerivedAddress"`
 * with SHA-256 (WebCrypto) and returns the first hash that is not a valid
 * Ed25519 point. `isOnCurve` mirrors curve25519-dalek `CompressedEdwardsY::
 * decompress`: y is read mod p with the sign bit ignored, and the point is on
 * the curve iff (y^2 - 1) / (d*y^2 + 1) is a square in GF(p).
 */

const P = (1n << 255n) - 19n;
const D_MOD = mod(-121665n * modInverse(121666n)); // Edwards curve constant d
const PDA_MARKER = new TextEncoder().encode('ProgramDerivedAddress');
const MAX_SEED_LEN = 32;
const MAX_SEEDS = 16;

function mod(a) {
  const r = a % P;
  return r < 0n ? r + P : r;
}

function modPow(base, exp) {
  let result = 1n;
  let b = mod(base);
  let e = exp;
  while (e > 0n) {
    if (e & 1n) result = (result * b) % P;
    b = (b * b) % P;
    e >>= 1n;
  }
  return result;
}

function modInverse(a) {
  return modPow(a, P - 2n);
}

/** True iff the 32 bytes decompress to an Ed25519 point (same rule as curve25519-dalek). */
export function isOnCurve(bytes) {
  if (!(bytes instanceof Uint8Array) || bytes.length !== 32) {
    throw new TypeError('isOnCurve expects 32 bytes');
  }
  let y = 0n;
  for (let i = 31; i >= 0; i--) {
    y = (y << 8n) | BigInt(i === 31 ? bytes[i] & 0x7f : bytes[i]);
  }
  y = mod(y);
  const y2 = (y * y) % P;
  const u = mod(y2 - 1n);
  const v = mod(D_MOD * y2 + 1n);
  // x = u * v^3 * (u * v^7)^((p-5)/8); then check v*x^2 == +-u.
  const v3 = (v * v * v) % P;
  const v7 = (v3 * v3 * v) % P;
  const x = (u * v3 * modPow(u * v7, (P - 5n) / 8n)) % P;
  const vx2 = (v * x * x) % P;
  if (vx2 === u) return true;
  return vx2 === mod(-u); // then x * sqrt(-1) is the root
}

/** SHA-256 via WebCrypto (Node 24 and Cloudflare Workers). */
async function sha256(bytes) {
  return new Uint8Array(await crypto.subtle.digest('SHA-256', bytes));
}

function concat(parts) {
  const total = parts.reduce((n, p) => n + p.length, 0);
  const out = new Uint8Array(total);
  let off = 0;
  for (const p of parts) {
    out.set(p, off);
    off += p.length;
  }
  return out;
}

/** `Pubkey::create_program_address`: returns null when the hash lands on the curve. */
export async function createProgramAddress(seeds, programIdBytes) {
  if (seeds.length > MAX_SEEDS) throw new Error(`At most ${MAX_SEEDS} seeds`);
  for (const s of seeds) {
    if (!(s instanceof Uint8Array) || s.length > MAX_SEED_LEN) {
      throw new Error(`Each seed must be a Uint8Array of at most ${MAX_SEED_LEN} bytes`);
    }
  }
  if (!(programIdBytes instanceof Uint8Array) || programIdBytes.length !== 32) {
    throw new TypeError('programId must be 32 bytes');
  }
  const hash = await sha256(concat([...seeds, programIdBytes, PDA_MARKER]));
  return isOnCurve(hash) ? null : hash;
}

/** `Pubkey::find_program_address`: returns `{ address: Uint8Array(32), bump }`. */
export async function findProgramAddress(seeds, programIdBytes) {
  for (let bump = 255; bump >= 0; bump--) {
    const address = await createProgramAddress([...seeds, Uint8Array.of(bump)], programIdBytes);
    if (address) return { address, bump };
  }
  throw new Error('Unable to find a viable program address bump seed');
}
