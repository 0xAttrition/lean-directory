// Shared live mint handler for GET /v1/mint/:address and the legacy GET /api/inspect?mint=.
// Facts and named flags only (PLAN.md "Honest Claim Wording" 4): the report has no overall
// pass/fail verdict, and its `proven` text is the plan's fixed sentence from mint-proof.
import { inspectLiveMint, isValidSolanaAddress, DEFAULT_RPC_URL } from '../../../packages/mint-proof/src/index.mjs';
import { createUpstreamBudget, UpstreamBudgetError, RETRY_AFTER_SECONDS } from './upstream-budget.mjs';

const BASE_HEADERS = {
  'content-type': 'application/json; charset=utf-8',
  'x-content-type-options': 'nosniff',
  'access-control-allow-origin': '*',
  'access-control-allow-methods': 'GET, POST, OPTIONS',
  'access-control-allow-headers': 'content-type',
};

// Seconds a response may be cached, by status. Anything else (400, 5xx, snapshot fallback) is no-store.
const CACHE_TTL = { 200: 60, 404: 30, 422: 60 };

// One budget per isolate, shared by every request this module serves.
let isolateBudget = null;

/** Mint address and the query params that change the response; unknown params are dropped. */
export function parseMintRequest(url) {
  const legacy = url.pathname === '/api/inspect';
  const match = legacy ? null : url.pathname.match(/^\/v1\/mint\/([^/]+)$/);
  if (!legacy && !match) return null;
  const q = url.searchParams;
  // Base58 never needs percent-encoding, so the raw path segment is the address (or invalid).
  const address = (legacy ? q.get('mint') || '' : match[1]).trim();
  // Legacy /api/inspect keeps its original defaults (snapshot fallback, Lean source included).
  const fallback = q.get('fallback') ?? (legacy ? 'snapshot' : null);
  const includeLean = q.get('includeLean') ?? (legacy ? '1' : null);
  return {
    address,
    feeConfig: (q.get('feeConfig') || '').trim() || null,
    fallback: fallback === 'snapshot' ? 'snapshot' : 'none',
    includeLean: includeLean === '1',
  };
}

/** Normalised cache key: same facts -> same key, whichever route or param order asked. */
export function mintCacheKey(p) {
  const key = new URL(`https://mint-cache.invalid/v1/mint/${p.address}`);
  if (p.feeConfig) key.searchParams.set('feeConfig', p.feeConfig);
  if (p.includeLean) key.searchParams.set('includeLean', '1');
  if (p.fallback === 'snapshot') key.searchParams.set('fallback', 'snapshot');
  return key.toString();
}

// Fixed public text per validated error code: [status, message].
const PUBLIC_ERRORS = {
  INVALID_ADDRESS: [400, 'Provide a Base58 Solana address that decodes to 32 bytes.'],
  MINT_NOT_FOUND: [404, 'Mint account not found on-chain.'],
  MALFORMED_MINT: [422, 'Account is not a decodable SPL Token or Token-2022 mint.'],
  INVALID_MINT_OWNER: [422, 'Account is not owned by the SPL Token or Token-2022 program.'],
  RPC_RATE_LIMITED: [503, 'Solana RPC is rate limited. Retry later.'],
  RPC_UNAVAILABLE: [503, 'Solana RPC is unavailable. Retry later.'],
  UPSTREAM_BUDGET_EXHAUSTED: [503, 'Upstream call budget exhausted. Retry later.'],
  UPSTREAM_CONCURRENCY_LIMIT: [503, 'Too many concurrent upstream calls. Retry later.'],
  UPSTREAM_UNAVAILABLE: [503, 'Solana RPC is unavailable. Retry later.'],
};
const SNAPSHOT_REASON = 'Live RPC unavailable; served bundled snapshot bytes.';

function replaceDeep(value, needle, replacement) {
  if (typeof value === 'string') return needle ? value.split(needle).join(replacement) : value;
  if (Array.isArray(value)) return value.map((v) => replaceDeep(v, needle, replacement));
  if (value && typeof value === 'object') {
    return Object.fromEntries(Object.entries(value).map(([k, v]) => [k, replaceDeep(v, needle, replacement)]));
  }
  return value;
}

function respond(body, status, { rpcUrl, ttl = 0, retryAfter = null, cache = 'MISS' } = {}) {
  let text = JSON.stringify(body);
  // Last line of defence for the URL itself (raw and percent-encoded); the real guard is fixed error text.
  if (rpcUrl && rpcUrl !== DEFAULT_RPC_URL) {
    for (const form of [rpcUrl, encodeURIComponent(rpcUrl), encodeURI(rpcUrl)]) text = text.split(form).join('[redacted]');
  }
  const headers = {
    ...BASE_HEADERS,
    'cache-control': ttl ? `public, max-age=${ttl}` : 'no-store',
    'x-mint-cache': cache,
  };
  if (retryAfter != null) headers['retry-after'] = String(retryAfter);
  return new Response(text, { status, headers });
}

/**
 * Handle a mint request, or return null if the path is not a mint route.
 * opts.fetchImpl: upstream fetch (defaults to this isolate's budgeted fetch).
 * opts.cache: a Cache API object (defaults to caches.default when present).
 */
export async function handleMintRequest(request, env = {}, opts = {}) {
  const url = new URL(request.url);
  const p = parseMintRequest(url);
  if (!p || request.method !== 'GET') return null;
  const rpcUrl = env.SOLANA_RPC_URL || DEFAULT_RPC_URL;

  if (!isValidSolanaAddress(p.address)) {
    return respond({ ok: false, apiVersion: 'v1', errorCode: 'INVALID_ADDRESS', error: 'Provide a Base58 Solana address that decodes to 32 bytes.' }, 400, { rpcUrl });
  }
  if (p.feeConfig && !isValidSolanaAddress(p.feeConfig)) {
    return respond({ ok: false, apiVersion: 'v1', errorCode: 'INVALID_ADDRESS', error: 'feeConfig must be a Base58 Solana address that decodes to 32 bytes.' }, 400, { rpcUrl });
  }

  const cache = opts.cache ?? globalThis.caches?.default ?? null;
  const cacheKey = mintCacheKey(p);
  if (cache) {
    const hit = await cache.match(cacheKey);
    if (hit) {
      const headers = new Headers(hit.headers);
      for (const [k, v] of Object.entries(BASE_HEADERS)) headers.set(k, v); // entries written by /mcp carry no CORS headers
      headers.set('x-mint-cache', 'HIT');
      return new Response(hit.body, { status: hit.status, headers });
    }
  }

  const upstream = opts.fetchImpl ?? (isolateBudget ??= createUpstreamBudget());
  let budgetError = null;
  const fetchImpl = async (...args) => {
    try {
      return await upstream(...args);
    } catch (err) {
      if (err instanceof UpstreamBudgetError) budgetError = err;
      throw err;
    }
  };

  let result;
  try {
    result = await inspectLiveMint(p.address, {
      rpcUrl,
      fetchImpl,
      feeConfigAddress: p.feeConfig,
      fallback: p.fallback,
      includeLean: p.includeLean,
    });
  } catch {
    // Unexpected (non-MintProofError) failure: report nothing about it, it may name the RPC.
    return respond({ ok: false, apiVersion: 'v1', errorCode: 'INTERNAL', error: 'Mint inspection failed.' }, 500, { rpcUrl });
  }

  if (!result.ok) {
    // Rebuild the error from fixed text: provider-controlled messages never leave the route.
    const code = budgetError?.code ?? result.errorCode;
    const known = Object.hasOwn(PUBLIC_ERRORS, code) ? PUBLIC_ERRORS[code] : null;
    const status = known?.[0] ?? ([400, 404, 422, 503].includes(result.httpStatus) ? result.httpStatus : 502);
    const body = {
      ok: false,
      apiVersion: 'v1',
      address: p.address,
      errorCode: known ? code : 'UPSTREAM_ERROR',
      error: known?.[1] ?? 'Upstream request failed.',
      fetchedAt: new Date().toISOString(),
    };
    if (status === 503) {
      const ra = Number(budgetError?.retryAfter ?? result.retryAfter);
      const retryAfter = Number.isInteger(ra) && ra >= 1 && ra <= 60 ? ra : RETRY_AFTER_SECONDS;
      return respond({ ...body, retryAfter }, 503, { rpcUrl, retryAfter });
    }
    const ttl = CACHE_TTL[status] ?? 0;
    const res = respond(body, status, { rpcUrl, ttl });
    if (cache && ttl) await cache.put(cacheKey, res.clone());
    return res;
  }

  if (result.source !== 'live-rpc' && result.fallbackReason) {
    // The fallback reason is an upstream error message and is copied into nested fields.
    result = replaceDeep(result, String(result.fallbackReason), SNAPSHOT_REASON);
  }

  // A snapshot fallback is not live data: never cache it as a live answer.
  const ttl = result.source === 'live-rpc' ? CACHE_TTL[200] : 0;
  const res = respond(result, 200, { rpcUrl, ttl });
  if (cache && ttl) await cache.put(cacheKey, res.clone());
  return res;
}
