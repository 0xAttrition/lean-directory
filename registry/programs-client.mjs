// Program status for the proven program badge. The green decision uses only our own evidence:
// the trusted CI record (solana-verify build hash + reproduced proofs + the deployment it saw) and
// our own hash and deploy slot of the live ProgramData. OtterSec status and the Otter Verify PDA are
// shown as supporting information and never raise a status.
// Zero dependencies, Worker-safe, no apps/workbench imports. Every network call goes through the
// injected fetchImpl so callers can add budgets and tests can mock it.
import { decodeBase58, encodeBase58 } from '../packages/mint-proof/src/index.mjs';
import { isAuthorSpec, programEntry } from './program-schema.mjs';
import { decodeProgramDataHeader } from '../packages/borsh-lean/src/index.mjs';

export const STATUS = Object.freeze({
  PROOFS_AT_COMMIT: 'build-verified, proofs-at-commit',
  STALE_PROOF: 'stale-proof',
  HASH_UNCHECKED: 'hash-unchecked',
  SELF_ATTESTED: 'self-attested',
  VERIFIED_BUILD_ONLY: 'verified-build-only',
  UNVERIFIED_BYTECODE: 'unverified-bytecode',
  UNVERIFIED: 'unverified',
  PROVIDER_UNAVAILABLE: 'provider-unavailable',
});

export const PROVIDER_URLS = Object.freeze({
  'mainnet-beta': 'https://verify.osec.io',
  devnet: 'https://verify-devnet.osec.io',
});

export const UPGRADEABLE_LOADER = 'BPFLoaderUpgradeab1e11111111111111111111111';
export const IMMUTABLE_LOADERS = ['BPFLoader2111111111111111111111111111111111', 'BPFLoader1111111111111111111111111111111111'];
export const PROGRAMDATA_METADATA_LEN = 45; // UpgradeableLoaderState::size_of_programdata_metadata()
// MAX_PERMITTED_DATA_LENGTH (10 MiB) plus the header: every loader-v3 program fits.
export const ELF_HASH_MAX_BYTES = 10 * 1024 * 1024 + PROGRAMDATA_METADATA_LEN;
export const ELF_CHUNK_BYTES = 1024 * 1024;
const HEX40 = /^[0-9a-f]{40}$/;

const SUMMARIES = {
  [STATUS.STALE_PROOF]: 'The program was redeployed or changed after the CI run that built it and reproduced the proofs.',
  [STATUS.HASH_UNCHECKED]: 'The deployed bytecode could not be hashed here (unsupported loader or size), so it is not compared with the CI build.',
  [STATUS.SELF_ATTESTED]: 'An attestation was submitted but CI has not reproduced it. No proof result is claimed.',
  [STATUS.VERIFIED_BUILD_ONLY]: 'OtterSec reports a verified build. No CI-reproduced proofs are attested for this program.',
  [STATUS.UNVERIFIED_BYTECODE]: 'Proofs were reproduced in CI, but the deployed bytecode does not match the CI build, so they do not bind to this program.',
  [STATUS.UNVERIFIED]: 'No verified build and no attestation for this program.',
  [STATUS.PROVIDER_UNAVAILABLE]: 'The verified-build provider or the RPC check did not answer. No status is claimed.',
};

const TRUSTED = [
  'The verify-programs workflow on the base branch, GitHub Actions, and the pinned solana-verify base image used for the CI build',
  'RPC node honesty for ProgramData upgrade authority, last deploy slot and ELF bytes',
  'rustc MIR, Charon, Aeneas, Aeneas Std (Mathlib), Anchor macros, CPI dispatch and sBPF compilation',
  'Wrapper correspondence between program handlers and the checked plain-Rust functions',
];

export class UpstreamError extends Error {}

// Otter Verify (github.com/otter-sec/otter-verify @ 3d66225, programs/otter-verify/src/lib.rs).
export const OTTER_VERIFY_PROGRAM = 'verifycLy8mB96wd9wqq3WDXQwM4oU6r42Th37Db9fC';
// OtterSec's whitelisted signers (solana-verified-programs-api @ d2c2ba9, src/onchain/otter.rs SIGNER_KEYS).
export const OTTER_SIGNERS = Object.freeze([
  '9VWiUUhgNoRwTH5NVehYJEDwcotwYX3VgW4MChiHPAqU',
  'CyJj5ejJAUveDXnLduJbkvwjxcmWJNqCuB9DR7AExrHn',
  '5vJwnLeyjV8uNJSp1zn7VLW8GwiQbcsQbGaVSwRmkE4r',
]);

const utf8 = new TextEncoder();
const sha256 = async (bytes) => new Uint8Array(await crypto.subtle.digest('SHA-256', bytes));

// ed25519 field arithmetic for the off-curve test only.
const P = 2n ** 255n - 19n;
const mod = (a) => ((a % P) + P) % P;
function modPow(b, e) {
  let r = 1n;
  b = mod(b);
  for (; e > 0n; e >>= 1n) {
    if (e & 1n) r = (r * b) % P;
    b = (b * b) % P;
  }
  return r;
}
const D = mod(-121665n * modPow(121666n, P - 2n));

/**
 * True when 32 bytes decompress to an ed25519 point, matching curve25519-dalek's
 * CompressedEdwardsY::decompress (y taken mod p with the sign bit cleared; valid iff
 * (y^2 - 1) / (d y^2 + 1) is a square). Solana's Pubkey::is_on_curve uses exactly that.
 */
export function isOnCurve(bytes) {
  let y = 0n;
  for (let i = 31; i >= 0; i--) y = (y << 8n) | BigInt(i === 31 ? bytes[i] & 0x7f : bytes[i]);
  y = mod(y);
  const y2 = (y * y) % P;
  const u = mod(y2 - 1n);
  const v = mod(D * y2 + 1n);
  if (u === 0n) return true;
  if (v === 0n) return false;
  return modPow((u * modPow(v, P - 2n)) % P, (P - 1n) / 2n) === 1n; // Euler's criterion
}

/** Pubkey::find_program_address. seeds: Uint8Array[] (each <= 32 bytes, at most 15). Returns { address, bump }. */
export async function findProgramAddress(seeds, programId) {
  if (seeds.length > 15 || seeds.some((s) => s.length > 32)) throw new Error('invalid PDA seeds');
  const tail = [...decodeBase58(programId), ...utf8.encode('ProgramDerivedAddress')];
  const prefix = seeds.flatMap((s) => [...s]);
  for (let bump = 255; bump >= 0; bump--) {
    const hash = await sha256(new Uint8Array([...prefix, bump, ...tail]));
    if (!isOnCurve(hash)) return { address: encodeBase58(hash), bump };
  }
  throw new Error('no viable PDA bump');
}

export const otterVerifyPda = (signer, programId) =>
  findProgramAddress([utf8.encode('otter_verify'), decodeBase58(signer), decodeBase58(programId)], OTTER_VERIFY_PROGRAM);

let buildParamsDisc;
/** Decode an Otter Verify BuildParams account (8-byte Anchor discriminator, then Borsh). Throws on any mismatch. */
export async function parseOtterBuildParams(bytes) {
  buildParamsDisc ??= (await sha256(utf8.encode('account:BuildParams'))).subarray(0, 8);
  if (bytes.length < 8 || buildParamsDisc.some((b, i) => bytes[i] !== b)) throw new Error('not a BuildParams account');
  const view = new DataView(bytes.buffer, bytes.byteOffset, bytes.byteLength);
  let o = 8;
  const need = (n) => { if (o + n > bytes.length) throw new Error('BuildParams truncated'); };
  const key = () => { need(32); o += 32; return encodeBase58(bytes.subarray(o - 32, o)); };
  const u32 = () => { need(4); o += 4; return view.getUint32(o - 4, true); };
  const str = () => { const n = u32(); need(n); o += n; return new TextDecoder('utf-8', { fatal: true }).decode(bytes.subarray(o - n, o)); };
  const address = key();
  const signer = key();
  const version = str();
  const gitUrl = str();
  const commit = str();
  const count = u32();
  if (count > 256) throw new Error('BuildParams args too long');
  const args = Array.from({ length: count }, str);
  need(8);
  const deploySlot = Number(view.getBigUint64(o, true));
  // Same rule as the API's arg_value: the entry after the flag, if any.
  const argValue = (flag) => { const i = args.indexOf(flag); return i >= 0 && i + 1 < args.length ? args[i + 1] : null; };
  return { address, signer, version, gitUrl, commit, args, deploySlot, libraryName: argValue('--library-name'), mountPath: argValue('--mount-path') };
}

/**
 * The build record that counts for a program: the Otter Verify PDA written by the program's upgrade
 * authority, else one written by an OtterSec whitelisted signer. This mirrors
 * get_otter_verify_params in solana-verified-programs-api. Records by any other uploader are ignored:
 * anyone can write a PDA under their own key for any program.
 */
export async function fetchBuildRecord(ctx, programId, authority) {
  const signers = [...(authority ? [authority] : []), ...OTTER_SIGNERS.filter((s) => s !== authority)];
  const pdas = await Promise.all(signers.map((s) => otterVerifyPda(s, programId)));
  // Same slot rule as getAccount, and one answer per PDA: a short list is incomplete, not absent.
  const { value } = await rpcCall(ctx, 'getMultipleAccounts', pdas.map((p) => p.address), {});
  if (!Array.isArray(value) || value.length !== pdas.length) throw new UpstreamError('rpc error response');
  for (const [i, acct] of value.entries()) {
    if (!acct || acct.owner !== OTTER_VERIFY_PROGRAM) continue;
    let rec;
    try { rec = await parseOtterBuildParams(b64(acct.data?.[0] ?? '')); } catch { continue; }
    if (rec.address !== programId || rec.signer !== signers[i]) continue;
    return { ...rec, pda: pdas[i].address, signerRole: signers[i] === authority ? 'upgrade-authority' : 'ottersec-signer' };
  }
  return null;
}

export function isValidProgramId(id) {
  if (typeof id !== 'string' || id.length < 32 || id.length > 44) return false;
  try { return decodeBase58(id).length === 32; } catch { return false; }
}

/** Lowercased bare https://github.com/owner/repo, or null. Strips /tree/..., /commit/..., .git and trailing slashes. */
export function normalizeRepoUrl(url) {
  const m = typeof url === 'string' && url.trim().match(/^https:\/\/github\.com\/([A-Za-z0-9_.-]+)\/([A-Za-z0-9_.-]+?)(?:\.git)?(?:\/.*)?$/i);
  return m ? `https://github.com/${m[1]}/${m[2]}`.toLowerCase() : null;
}

const sha256Hex = (v) => (typeof v === 'string' && /^[0-9a-f]{64}$/i.test(v) ? v.toLowerCase() : null);

/** Parse a verify.osec.io /status body. Throws on a body that is not the documented shape. */
export function parseOtterSecStatus(body) {
  if (!body || typeof body.is_verified !== 'boolean') throw new UpstreamError('ottersec malformed response');
  const str = (v) => (typeof v === 'string' ? v : '');
  let commit = null;
  if (body.commit === undefined) {
    // Fallback only when the top-level field is absent: a commit embedded in repo_url.
    commit = str(body.repo_url).match(/\/(?:commit|tree)\/([0-9a-fA-F]{40})(?:\/|$)/)?.[1]?.toLowerCase() ?? null;
  } else if (HEX40.test(str(body.commit).toLowerCase())) {
    commit = body.commit.toLowerCase(); // "None", "" and null stay null
  }
  return {
    isVerified: body.is_verified,
    // Only a SHA-256 hex digest counts as a hash; anything else (controls included) is absent.
    onChainHash: sha256Hex(body.on_chain_hash),
    executableHash: sha256Hex(body.executable_hash),
    repoUrl: normalizeRepoUrl(body.repo_url),
    commit,
    lastVerifiedAt: body.last_verified_at ?? null, // provider sends no timezone
    isFrozen: body.is_frozen === true,
    isClosed: body.is_closed === true,
  };
}

// Plain loop: about 30x faster than Uint8Array.from(atob(s), fn), which matters for 10 MiB programs.
export const b64 = (s) => {
  const bin = atob(s);
  const out = new Uint8Array(bin.length);
  for (let i = 0; i < bin.length; i++) out[i] = bin.charCodeAt(i);
  return out;
};

/**
 * Parse the first 45 bytes of a ProgramData account (bincode UpgradeableLoaderState::ProgramData)
 * with borsh-lean's mirror of the kernel-checked BorshLean.Solana.ProgramData.decode.
 */
export function parseProgramDataHeader(bytes) {
  const h = decodeProgramDataHeader(bytes);
  if (!h) {
    throw new UpstreamError(bytes.length < PROGRAMDATA_METADATA_LEN ? 'rpc programdata too short'
      : new DataView(bytes.buffer, bytes.byteOffset, 4).getUint32(0, true) !== 3 ? 'rpc account is not ProgramData'
      : 'rpc programdata malformed'); // Option tag is 0 or 1, nothing else
  }
  return { lastDeploySlot: slotNumber(h.slot), authority: h.authority ? encodeBase58(h.authority) : null };
}

/** A u64 slot read from account data as a Number; one past 2^53 cannot be shown exactly, so it is malformed. */
export function slotNumber(slot) {
  if (slot > BigInt(Number.MAX_SAFE_INTEGER)) throw new UpstreamError('rpc deploy slot out of range');
  return Number(slot);
}

/** solana-verify on-chain hash: SHA-256 of ProgramData after the 45-byte header, trailing zero bytes trimmed. */
export async function hashProgramElf(programData) {
  let end = programData.length;
  while (end > PROGRAMDATA_METADATA_LEN && programData[end - 1] === 0) end--;
  const digest = await crypto.subtle.digest('SHA-256', programData.subarray(PROGRAMDATA_METADATA_LEN, end));
  return [...new Uint8Array(digest)].map((b) => b.toString(16).padStart(2, '0')).join('');
}

export async function getJson(fetchImpl, which, url, init, timeoutMs) {
  let res;
  try {
    res = await fetchImpl(url, { ...init, signal: AbortSignal.timeout(timeoutMs) });
  } catch (err) {
    throw new UpstreamError(`${which} ${err?.name === 'TimeoutError' ? 'timeout' : 'request failed'}`);
  }
  if (!res.ok) {
    res.body?.cancel().catch(() => {});
    throw new UpstreamError(`${which} http ${res.status}`);
  }
  // Read as a stream and stop at the ceiling, so an oversized answer is never buffered or parsed.
  const max = MAX_BODY_BYTES[which];
  const chunks = [];
  let size = 0;
  try {
    const reader = res.body?.getReader();
    for (let r = await reader?.read(); r && !r.done; r = await reader.read()) {
      size += r.value.byteLength;
      if (size > max) {
        reader.cancel().catch(() => {});
        throw new UpstreamError(`${which} response too large`);
      }
      chunks.push(r.value);
    }
    return JSON.parse(await new Blob(chunks).text());
  } catch (err) {
    if (err instanceof UpstreamError) throw err;
    throw new UpstreamError(`${which} ${err?.name === 'TimeoutError' ? 'timeout' : 'malformed response'}`);
  }
}

// rpc: one 1 MiB account slice is about 1.4 MB of base64 in JSON. ottersec: a /status body is under 1 KB.
const MAX_BODY_BYTES = { rpc: 2 * 1024 * 1024, ottersec: 64 * 1024 };

/**
 * One JSON-RPC call; returns result. When ctx.minContextSlot is set (or withSlot), the call asks for at
 * least that slot, fails if answered from an older or missing one, and raises it to the slot it got,
 * so a run of reads never goes back in time.
 */
async function rpcCall(ctx, method, params, config, withSlot) {
  const min = ctx.minContextSlot;
  const send = () => getJson(ctx.fetchImpl, 'rpc', ctx.rpcUrl, {
    method: 'POST',
    headers: { 'content-type': 'application/json' },
    body: JSON.stringify({ jsonrpc: '2.0', id: 1, method, params: [params, { encoding: 'base64', commitment: 'confirmed', ...config, ...(min != null && { minContextSlot: min }) }] }),
  }, ctx.timeoutMs);
  let body = await send();
  // -32016: this load-balanced node lags the one that answered before. One retry after a short wait.
  if (body?.error?.code === -32016) {
    await new Promise((r) => setTimeout(r, 500));
    body = await send();
    if (body?.error?.code === -32016) throw new UpstreamError('rpc context slot not reached');
  }
  if (body?.error || !body?.result || typeof body.result !== 'object') throw new UpstreamError('rpc error response');
  const slot = body.result.context?.slot;
  if ((withSlot || min != null) && !(Number.isSafeInteger(slot) && slot >= 0)) throw new UpstreamError('rpc context slot missing');
  if (min != null) {
    if (slot < min) throw new UpstreamError('rpc context slot older than an earlier read');
    ctx.minContextSlot = slot;
  }
  return body.result;
}

/** An account value has every field verify reads, in the documented types; anything else is malformed. */
const isAccount = (v) => typeof v === 'object' && isValidProgramId(v.owner) && typeof v.executable === 'boolean'
  && Number.isSafeInteger(v.space) && v.space >= 0
  && Array.isArray(v.data) && typeof v.data[0] === 'string' && v.data[1] === 'base64';

/**
 * getAccountInfo value (null only when the RPC says so explicitly); withSlot returns { value, slot }.
 * Reads never go back in time while ctx.minContextSlot is set (rpcCall).
 */
export async function getAccount(ctx, address, dataSlice, { withSlot = false } = {}) {
  const { value, context } = await rpcCall(ctx, 'getAccountInfo', address, dataSlice ? { dataSlice } : {}, withSlot);
  if (value !== null && !isAccount(value)) throw new UpstreamError('rpc malformed account');
  return withSlot ? { value, slot: context.slot } : value;
}

export async function readHeader(ctx, programDataAddress) {
  const pd = await getAccount(ctx, programDataAddress, { offset: 0, length: PROGRAMDATA_METADATA_LEN });
  if (!pd || pd.owner !== UPGRADEABLE_LOADER) throw new UpstreamError('rpc programdata missing');
  return { header: parseProgramDataHeader(b64(pd.data?.[0] ?? '')), space: pd.space };
}

/** Download an account's data in slices. Any gap, short slice or owner change fails closed. */
export async function readAccountBytes(ctx, address, space, owner) {
  const buf = new Uint8Array(space);
  for (let offset = 0; offset < space; offset += ELF_CHUNK_BYTES) {
    const length = Math.min(ELF_CHUNK_BYTES, space - offset);
    const part = await getAccount(ctx, address, { offset, length });
    const bytes = part && part.owner === owner ? b64(part.data?.[0] ?? '') : null;
    if (!bytes || bytes.length !== length) throw new UpstreamError('rpc programdata malformed');
    buf.set(bytes, offset);
  }
  return buf;
}

/**
 * Download ProgramData in slices; any gap, short slice or change during the read fails closed.
 * Returns the bytes; hashProgramElf gives the solana-verify hash.
 */
export async function readProgramData(ctx, programDataAddress, space, header) {
  const buf = await readAccountBytes(ctx, programDataAddress, space, UPGRADEABLE_LOADER);
  // Every byte-changing loader-v3 instruction sets a new slot (agave bpf_loader lib.rs @ 5ea7899,
  // lines 410, 617, 1081), so an unchanged header before and after the read means one deployment.
  const after = (await readHeader(ctx, programDataAddress)).header;
  const first = parseProgramDataHeader(buf.subarray(0, PROGRAMDATA_METADATA_LEN));
  for (const h of [first, after]) {
    if (h.lastDeploySlot !== header.lastDeploySlot || h.authority !== header.authority) throw new UpstreamError('rpc programdata changed during read');
  }
  return buf;
}

/**
 * Upgrade authority facts for a program. With wantHash, also our own ELF hash (onChainHash), read in
 * slices up to ctx.elfHashMaxBytes; larger programs and other loaders get onChainHash null.
 */
export async function fetchChainFacts(ctx, programId, { wantHash }) {
  const none = { programDataAddress: null, lastDeploySlot: null, authority: null, onChainHash: null };
  const account = await getAccount(ctx, programId, { offset: 0, length: 36 });
  if (!account) return { checked: true, exists: false, mutable: null, ...none };
  if (IMMUTABLE_LOADERS.includes(account.owner)) return { checked: true, exists: true, mutable: false, ...none };
  const data = b64(account.data?.[0] ?? '');
  if (account.owner !== UPGRADEABLE_LOADER || data.length < 36 || new DataView(data.buffer).getUint32(0, true) !== 2) {
    return { checked: false, exists: true, mutable: null, ...none };
  }
  const programDataAddress = encodeBase58(data.subarray(4, 36));
  const { header, space } = await readHeader(ctx, programDataAddress);
  let onChainHash = null;
  if (wantHash && Number.isInteger(space) && space >= PROGRAMDATA_METADATA_LEN && space <= ctx.elfHashMaxBytes) {
    onChainHash = await hashProgramElf(await readProgramData(ctx, programDataAddress, space, header));
  }
  return { checked: true, exists: true, programDataAddress, ...header, mutable: header.authority !== null, onChainHash };
}

/**
 * The state machine. Pure. provider = parseOtterSecStatus output, chain = fetchChainFacts output,
 * entry = programEntry output or null. Green needs: a CI record, our hash of the live ELF equal to the
 * CI build hash, and the live deployment equal to the one the CI run saw. OtterSec only labels
 * programs that have no attestation.
 */
export function decideStatus({ provider, chain, entry }) {
  const liveHash = chain.onChainHash ?? provider.onChainHash;
  const binding = {
    ciBuildMatch: null,
    deploymentMatch: null,
    onChainHashSource: chain.onChainHash ? 'self-hashed-rpc' : 'unchecked',
    ottersecHashMatch: chain.exists !== false && !!provider.executableHash && liveHash === provider.executableHash,
  };
  if (!entry) {
    const verified = provider.isVerified && binding.ottersecHashMatch && !provider.isClosed;
    return { status: verified ? STATUS.VERIFIED_BUILD_ONLY : STATUS.UNVERIFIED, binding };
  }
  const rec = entry.record;
  if (!rec) return { status: STATUS.SELF_ATTESTED, binding };
  if (chain.exists === false) return { status: STATUS.UNVERIFIED_BYTECODE, binding };
  if (!chain.onChainHash) return { status: STATUS.HASH_UNCHECKED, binding };
  binding.ciBuildMatch = chain.onChainHash === rec.build.executableHash;
  binding.deploymentMatch = chain.programDataAddress === rec.deployment.programDataAddress && chain.lastDeploySlot === rec.deployment.lastDeploySlot;
  if (!binding.deploymentMatch) return { status: STATUS.STALE_PROOF, binding };
  if (!binding.ciBuildMatch) return { status: STATUS.UNVERIFIED_BYTECODE, binding };
  return { status: STATUS.PROOFS_AT_COMMIT, binding };
}

const scopeText = (refinements) => [...new Set(refinements.map((r) => r.spec))].join(' + ');

function attestationView(entry) {
  if (!entry) return { present: false };
  const { input, record } = entry;
  const view = {
    present: true,
    ciReproduced: !!record,
    name: input.name,
    repository: input.repository,
    proof: { method: input.proof.method, crateDir: input.proof.crateDir, requested: input.proof.refinements,
      ...(input.proof.customSpecPath !== undefined ? { customSpecPath: input.proof.customSpecPath } : {}) },
    coverage: input.coverage ?? { outOfScope: [] },
  };
  if (record) {
    const p = record.prove;
    Object.assign(view, { reproducedAt: record.reproducedAt, ciRunUrl: record.ciRunUrl, verifierCommit: record.verifierCommit, build: record.build, deployment: record.deployment });
    Object.assign(view.proof, {
      mode: p.mode,
      toolchains: p.toolchains,
      refinements: p.refinements, // proven obligations from the trusted runner, never from the input
      sorryCount: p.sorryCount,
      customAxiomCount: p.customAxiomCount,
      axioms: p.axioms,
      sourceSha256: p.sourceSha256,
      ...(p.customSpec ? { customSpec: p.customSpec } : {}),
    });
  }
  return view;
}

export function contextFor(cfg) {
  return { fetchImpl: cfg.fetchImpl ?? fetch, rpcUrl: cfg.rpcUrl, timeoutMs: cfg.timeoutMs ?? 8000, elfHashMaxBytes: cfg.elfHashMaxBytes ?? ELF_HASH_MAX_BYTES };
}

const unavailable = (head, err, checkedAt) => ({
  httpStatus: 503,
  // Never echo upstream URLs (the RPC URL is a secret); UpstreamError messages are fixed strings.
  body: { ok: false, ...head, status: STATUS.PROVIDER_UNAVAILABLE, statusSummary: SUMMARIES[STATUS.PROVIDER_UNAVAILABLE], reason: err instanceof UpstreamError ? err.message : 'upstream check failed', checkedAt },
});

/**
 * Full program status. Returns { httpStatus, body }.
 * cfg: { programId, cluster, entries, fetchImpl, rpcUrl, providerUrl, publicOrigin, timeoutMs, elfHashMaxBytes, now }
 */
export async function getProgramStatus(cfg) {
  const { programId, cluster = 'mainnet-beta', entries = [], now = () => new Date() } = cfg;
  const publicOrigin = cfg.publicOrigin || 'https://lean.directory';
  if (!isValidProgramId(programId)) {
    return { httpStatus: 400, body: { ok: false, apiVersion: 'v1', error: 'Provide a valid base58 Solana program ID (32 bytes).' } };
  }
  const providerBase = (cfg.providerUrl || PROVIDER_URLS[cluster] || '').replace(/\/+$/, '');
  const endpoint = `${providerBase}/status/${programId}`;
  const raw = entries.find((e) => e.input?.programId === programId && e.input?.cluster === cluster);
  const entry = raw ? programEntry(raw.input, raw.record) : null;
  const checkedAt = now().toISOString();
  const head = { apiVersion: 'v1', programId, cluster };
  const ctx = contextFor(cfg);

  let provider;
  let chain;
  let buildRecord = null;
  try {
    if (!ctx.rpcUrl || !providerBase) throw new UpstreamError('rpc or provider not configured');
    provider = parseOtterSecStatus(await getJson(ctx.fetchImpl, 'ottersec', endpoint, { headers: { accept: 'application/json' } }, ctx.timeoutMs));
    // Full hashing only for CI-reproduced registry entries: bounded set, and the only case it decides.
    chain = await fetchChainFacts(ctx, programId, { wantHash: !!entry?.record });
  } catch (err) {
    return unavailable(head, err, checkedAt);
  }
  if (entry?.record && chain.exists) {
    // Supporting evidence only; a failed or absent read changes nothing.
    try { buildRecord = await fetchBuildRecord(ctx, programId, chain.authority); } catch { buildRecord = null; }
  }

  const { status, binding } = decideStatus({ provider, chain, entry });
  const record = entry?.record;
  // A valid record with author.* specs always carries customSpec (validateProgramRecord), so one branch covers it.
  const cs = record?.prove.customSpec;
  const at = record && `at commit ${record.input.repository.commit.slice(0, 12)} (0 sorry, 0 custom axioms)`;
  const proven = !record ? []
    : cs ? [`CI reproduced Lean 4 theorems ${record.prove.refinements.map((r) => `${r.theorem} (${r.function}, ${r.spec})`).join(', ')} ${at}. Each states what the author-supplied spec file ${cs.path} (sha256 ${cs.sha256}) says; read that file to see what was proved.`]
    : [`CI reproduced Lean 4 refinement theorems ${record.prove.refinements.map((r) => `${r.theorem} (${r.function} refines ${r.spec})`).join(', ')} ${at}`];
  const statusSummary = status !== STATUS.PROOFS_AT_COMMIT ? SUMMARIES[status]
    : cs ? `Author-supplied spec, not a Lean Directory spec: the deployed bytecode matches the CI build of the attested commit and config, unchanged since that run; ${record.prove.refinements.length} theorem(s) stating what spec file ${cs.path} (sha256 ${cs.sha256.slice(0, 12)}) says reproduced in the same run.`
    : `The deployed bytecode matches the CI build of the attested commit and config, unchanged since that run; ${record.prove.refinements.length} refinement(s) of ${scopeText(record.prove.refinements)} reproduced in the same run.`;
  const { onChainHash, ...upgradeAuthority } = chain;
  return {
    httpStatus: 200,
    body: {
      ok: true,
      ...head,
      status,
      statusSummary,
      binding,
      onChainHash,
      verifiedBuild: {
        role: 'supporting information; not used for proof status',
        provider: 'ottersec-verify',
        endpoint,
        isVerified: provider.isVerified,
        onChainHash: provider.onChainHash,
        executableHash: provider.executableHash,
        repoUrl: provider.repoUrl,
        commit: provider.commit,
        lastVerifiedAt: provider.lastVerifiedAt,
        isFrozen: provider.isFrozen,
        isClosed: provider.isClosed,
        buildRecord,
      },
      upgradeAuthority,
      attestation: attestationView(entry),
      proven,
      trusted: cs ? [...TRUSTED, `Author-supplied spec file ${cs.path} (sha256 ${cs.sha256}): written by the crate author, not reviewed by Lean Directory. Read the file to see what was proved.`] : TRUSTED,
      badgeUrl: `${publicOrigin}/v1/programs/${programId}/badge.svg`,
      checkedAt,
    },
  };
}

/** True when a status body carries a proof claim and must be revalidated before reuse. */
export const isProofBearing = (body) => body?.attestation?.ciReproduced === true;

/**
 * Cheap revalidation of a cached body: re-read the 45-byte ProgramData header. Same slot and authority
 * means the same bytes (see hashProgramData). Returns the body with revalidatedAt, or null when the
 * deployment changed (recompute). Throws on upstream failure (caller answers provider-unavailable).
 */
export async function revalidateStatus(body, cfg) {
  if (!isProofBearing(body)) return body;
  const u = body.upgradeAuthority;
  if (!u?.programDataAddress) return null;
  const ctx = contextFor(cfg);
  if (!ctx.rpcUrl) throw new UpstreamError('rpc or provider not configured');
  let header;
  try { ({ header } = await readHeader(ctx, u.programDataAddress)); } catch (err) {
    if (err instanceof UpstreamError && /missing|not ProgramData|malformed/.test(err.message)) return null;
    throw err;
  }
  if (header.lastDeploySlot !== u.lastDeploySlot || header.authority !== u.authority) return null;
  return { ...body, revalidatedAt: (cfg.now ?? (() => new Date()))().toISOString() };
}

/** GET /v1/programs body. entries: [{ input, record }] from the generated programs index. */
export function listPrograms(entries = [], { method, spec, cluster } = {}) {
  const programs = entries
    .map((e) => programEntry(e.input, e.record))
    .filter(({ input }) => (!method || input.proof.method === method) && (!spec || input.proof.refinements.some((r) => r.spec === spec)) && (!cluster || input.cluster === cluster))
    .map(({ input, record }) => ({
      programId: input.programId,
      cluster: input.cluster,
      name: input.name,
      repository: input.repository,
      method: input.proof.method,
      requested: input.proof.refinements,
      ciReproduced: !!record,
      reproducedAt: record?.reproducedAt ?? null,
    }));
  return { ok: true, apiVersion: 'v1', count: programs.length, programs };
}

export function escapeXml(s) {
  return String(s).replace(/[&<>"']/g, (c) => ({ '&': '&amp;', '<': '&lt;', '>': '&gt;', '"': '&quot;', "'": '&apos;' })[c]);
}

// Primer colours.
const COLORS = { green: '#1a7f37', amber: '#9a6700', red: '#cf222e', grey: '#59636e' };

/** Badge message and colour for a status body. Names scope, never a theorem count, never a safety claim. */
export function badgeContent(body) {
  const status = body?.status;
  const a = body?.attestation;
  const refinements = a?.proof?.refinements;
  if (status === STATUS.PROOFS_AT_COMMIT && refinements?.length) {
    const mutable = body.upgradeAuthority?.mutable;
    const qualifier = mutable === false ? 'immutable' : mutable === true ? 'upgradeable' : 'mutability unknown';
    const fns = new Set(refinements.map((r) => r.function)).size;
    // Author specs are never green or amber (those mean a Lean Directory spec); a missing hash shows nothing.
    const cs = a.proof.customSpec;
    if (cs !== undefined || refinements.some((r) => isAuthorSpec(r.spec))) {
      return typeof cs?.sha256 === 'string' && /^[0-9a-f]{64}$/.test(cs.sha256)
        ? { text: `${fns} fns meet author spec ${cs.sha256.slice(0, 8)} (${qualifier})`, color: COLORS.grey }
        : { text: 'status unavailable', color: COLORS.grey };
    }
    return {
      text: `${fns} fns refine ${scopeText(refinements)} (${a.proof.method}, ${qualifier})`,
      color: mutable === false ? COLORS.green : COLORS.amber,
    };
  }
  const table = {
    [STATUS.STALE_PROOF]: ['stale proof (redeployed since CI)', COLORS.amber],
    [STATUS.HASH_UNCHECKED]: ['bytecode not checked', COLORS.grey],
    [STATUS.SELF_ATTESTED]: ['self-attested (not CI-verified)', COLORS.grey],
    [STATUS.VERIFIED_BUILD_ONLY]: ['build verified · 0 proofs', COLORS.grey],
    [STATUS.UNVERIFIED_BYTECODE]: ['unverified', COLORS.red],
    [STATUS.UNVERIFIED]: ['unverified', COLORS.grey],
  };
  const [text, color] = table[status] ?? ['status unavailable', COLORS.grey];
  return { text, color };
}

/** Flat SVG badge. theme: 'dark' (default) or 'light' changes the label side only. */
export function renderBadgeSvg(body, { theme = 'dark' } = {}) {
  const label = 'lean.directory';
  const { text, color } = badgeContent(body);
  // shortcut: width from a fixed 6.5px/char estimate for 11px Verdana; fine for these ASCII-heavy strings.
  const w = (s) => Math.round(s.length * 6.5) + 12;
  const lw = w(label);
  const rw = w(text);
  const leftBg = theme === 'light' ? '#eaeef2' : '#24292f';
  const leftFg = theme === 'light' ? '#1f2328' : '#ffffff';
  const t = escapeXml(text);
  const title = escapeXml(`${label}: ${text}`);
  return `<svg xmlns="http://www.w3.org/2000/svg" width="${lw + rw}" height="20" role="img" aria-label="${title}">`
    + `<title>${title}</title>`
    + `<rect width="${lw}" height="20" fill="${leftBg}"/>`
    + `<rect x="${lw}" width="${rw}" height="20" fill="${color}"/>`
    + `<g font-family="Verdana,DejaVu Sans,sans-serif" font-size="11" text-anchor="middle">`
    + `<text x="${lw / 2}" y="14" fill="${leftFg}">${label}</text>`
    + `<text x="${lw + rw / 2}" y="14" fill="#ffffff">${t}</text>`
    + `</g></svg>`;
}
