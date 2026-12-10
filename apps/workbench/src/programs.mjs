// Worker wrapper for /v1/programs, /v1/programs/:programId and /v1/programs/:programId/badge.svg.
// Pure apart from what is injected: opts.fetchImpl (wrap it with the upstream budget), opts.cache
// (caches.default or a test double), opts.entries (the generated programs index).
import { getProgramStatus, listPrograms, renderBadgeSvg, revalidateStatus, isProofBearing, STATUS } from '../../../registry/programs-client.mjs';
import { RETRY_AFTER_SECONDS } from './upstream-budget.mjs';

const EDGE_TTL = 300;
const CACHEABLE = `public, max-age=${EDGE_TTL}, stale-while-revalidate=600`;
// Proof-bearing answers are revalidated against the chain on every request here; downstream HTTP
// caches must revalidate too, so they get no freshness window.
const PROOF_BEARING = 'no-cache, max-age=0';
const BASE_HEADERS = {
  'access-control-allow-origin': '*',
  'x-content-type-options': 'nosniff',
};

function respond(body, status, cacheControl, svg) {
  const headers = svg
    ? { ...BASE_HEADERS, 'content-type': 'image/svg+xml; charset=utf-8', 'content-security-policy': "default-src 'none'; style-src 'unsafe-inline'" }
    : { ...BASE_HEADERS, 'content-type': 'application/json; charset=utf-8' };
  // An upstream failure says when to try again (the budget replays failures for that long).
  const retry = status === 503 ? { 'retry-after': String(RETRY_AFTER_SECONDS) } : {};
  return new Response(svg ? body : JSON.stringify(body), { status, headers: { ...headers, 'cache-control': cacheControl, ...retry } });
}

/** Edge-cache key for a program status body; /mcp check_program uses the same builder. */
export const programCacheKey = (cluster, programId) => `https://programs-status.cache/${cluster}/${encodeURIComponent(programId)}`;

/** Returns a Response for /v1/programs routes, or null when the path is not one of them. */
export async function handleProgramsRequest(request, env = {}, opts = {}) {
  const url = new URL(request.url);
  const m = url.pathname.match(/^\/v1\/programs(?:\/([^/]+)(\/badge\.svg)?)?\/?$/);
  if (!m) return null;
  if (request.method !== 'GET' && request.method !== 'HEAD') {
    return respond({ ok: false, error: 'Method not allowed' }, 405, 'no-store', false);
  }
  const entries = opts.entries ?? [];
  if (!m[1]) {
    const q = url.searchParams;
    return respond(listPrograms(entries, { method: q.get('method'), spec: q.get('spec'), cluster: q.get('cluster') }), 200, CACHEABLE, false);
  }

  let programId;
  try { programId = decodeURIComponent(m[1]); } catch { programId = ''; }
  const cfg = {
    programId,
    cluster: env.SOLANA_CLUSTER || 'mainnet-beta',
    entries,
    fetchImpl: opts.fetchImpl ?? fetch,
    rpcUrl: env.SOLANA_RPC_URL,
    providerUrl: env.OTTERSEC_VERIFY_API_URL,
    publicOrigin: env.PUBLIC_ORIGIN,
    now: opts.now,
  };

  // The edge cache holds the status body (shared by JSON and badge), never a rendered response.
  const cache = opts.cache;
  const cacheKey = new Request(programCacheKey(cfg.cluster, programId));
  let result = null;
  const hit = cache && (await cache.match(cacheKey));
  if (hit) {
    try {
      const fresh = await revalidateStatus(await hit.json(), cfg);
      if (fresh) result = { httpStatus: 200, body: fresh };
    } catch {
      // Revalidation failed: answer neutral, never the cached claim.
      result = { httpStatus: 503, body: { ok: false, apiVersion: 'v1', programId, cluster: cfg.cluster, status: STATUS.PROVIDER_UNAVAILABLE, reason: 'revalidation failed' } };
    }
  }
  if (!result) {
    result = await getProgramStatus(cfg);
    if (cache && result.httpStatus === 200) {
      await cache.put(cacheKey, new Response(JSON.stringify(result.body), { headers: { 'cache-control': `max-age=${EDGE_TTL}` } }));
    }
  }

  const { httpStatus, body } = result;
  // provider-unavailable and bad requests are never cached anywhere.
  const cacheControl = httpStatus !== 200 ? 'no-store' : isProofBearing(body) ? PROOF_BEARING : CACHEABLE;
  if (m[2] && httpStatus !== 400) {
    // The badge answers 200 even when the provider is down so README images render the neutral state.
    const theme = url.searchParams.get('theme') === 'light' ? 'light' : 'dark';
    return respond(renderBadgeSvg(body, { theme }), 200, cacheControl, true);
  }
  return respond(body, httpStatus, cacheControl, false);
}
