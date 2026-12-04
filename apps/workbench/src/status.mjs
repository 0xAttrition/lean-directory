// GET /v1/status: whether each live dependency answered the external monitor's last check.
// The monitor supplies observations only. Cadence and stale windows live here, so a source can never
// make a check look fresh by reporting a longer interval.

/** Six checks, in display order. Windows: twice the cadence plus 5 minutes (10 min checks, program every 30). */
export const STATUS_CHECKS = [
  { key: 'site', label: 'Site', staleAfterMinutes: 25 },
  { key: 'registry', label: 'Registry', staleAfterMinutes: 25 },
  { key: 'mint', label: 'Mint lookup', staleAfterMinutes: 25 },
  { key: 'program', label: 'Program lookup', staleAfterMinutes: 65 },
  { key: 'mcp', label: 'MCP', staleAfterMinutes: 25 },
  { key: 'firewall', label: 'Firewall', staleAfterMinutes: 25 },
];

export const SKEW_MS = 2 * 60_000;
export const RAW_CACHE_MS = 60_000;
const SOURCE_TIMEOUT_MS = 5_000;
const SOURCE_MAX_CHARS = 16_384;
const RAW_CACHE_KEY = 'https://status-source.cache/observations';

const time = (v) => (typeof v === 'string' ? Date.parse(v) : NaN);

/** One check's state from one observation. Total: every input is up, down or stale. */
export function evaluateCheck(obs, def, nowMs) {
  const checked = time(obs?.lastCheckedAt);
  const good = time(obs?.lastGoodAt);
  const fails = obs?.fails;
  let state;
  if (!Number.isFinite(checked) || !Number.isFinite(good) || !Number.isInteger(fails) || fails < 0) state = 'stale';
  else if (checked > nowMs + SKEW_MS || nowMs - checked > def.staleAfterMinutes * 60_000) state = 'stale';
  else state = fails > 0 || good !== checked ? 'down' : 'up';
  return {
    key: def.key,
    label: def.label,
    state,
    staleAfterMinutes: def.staleAfterMinutes,
    // Normalised, so the response never echoes a source string verbatim.
    lastCheckedAt: Number.isFinite(checked) ? new Date(checked).toISOString() : null,
    lastGoodAt: Number.isFinite(good) ? new Date(good).toISOString() : null,
  };
}

export function rollup(states) {
  if (states.every((s) => s === 'up')) return 'up';
  if (states.every((s) => s === 'down')) return 'down';
  if (states.includes('down')) return 'degraded';
  return 'stale';
}

/** The public body. `observations` is the source's object keyed by check, or null when the source failed. */
export function evaluateStatus(observations, sourceStatus, nowMs) {
  const checks = STATUS_CHECKS.map((def) => evaluateCheck(observations?.[def.key], def, nowMs));
  return {
    ok: true,
    apiVersion: 'v1',
    overall: rollup(checks.map((c) => c.state)),
    evaluatedAt: new Date(nowMs).toISOString(),
    source: { kind: 'external-monitor', status: sourceStatus },
    checks,
  };
}

// Decoded keys of the top-level object of already-valid JSON, repeats kept ("mint" counts as "mint").
function topLevelKeys(text) {
  const keys = [];
  let depth = 0;
  for (let i = 0; i < text.length; i++) {
    const ch = text[i];
    if (ch === '"') {
      let j = i + 1;
      while (text[j] !== '"') j += text[j] === '\\' ? 2 : 1;
      if (depth === 1 && /^\s*:/.test(text.slice(j + 1, j + 64))) keys.push(JSON.parse(text.slice(i, j + 1)));
      i = j;
    } else if (ch === '{' || ch === '[') depth++;
    else if (ch === '}' || ch === ']') depth--;
  }
  return keys;
}

/**
 * Reads the monitor at env.STATUS_SOURCE_URL (a secret; unset means every check is stale).
 * Never throws: { status: 'ok' | 'unconfigured' | 'unavailable', observations }.
 */
export async function fetchObservations(env = {}, { fetchImpl = globalThis.fetch } = {}) {
  if (typeof env.STATUS_SOURCE_URL !== 'string' || !env.STATUS_SOURCE_URL) return { status: 'unconfigured', observations: null };
  const unavailable = { status: 'unavailable', observations: null };
  try {
    const res = await fetchImpl(env.STATUS_SOURCE_URL, { headers: { accept: 'application/json' }, signal: AbortSignal.timeout(SOURCE_TIMEOUT_MS) });
    if (res?.status !== 200) return unavailable;
    const text = await res.text();
    if (text.length > SOURCE_MAX_CHARS) return unavailable;
    const observations = JSON.parse(text);
    if (!observations || typeof observations !== 'object' || Array.isArray(observations)) return unavailable;
    // JSON.parse keeps the last of a repeated key silently; a repeated check is ambiguous, so it reads as missing.
    const seen = topLevelKeys(text);
    for (const { key } of STATUS_CHECKS) if (seen.filter((k) => k === key).length > 1) delete observations[key];
    return { status: 'ok', observations };
  } catch {
    return unavailable;
  }
}

/**
 * Raw observations are cached at most RAW_CACHE_MS and re-evaluated against now on every request,
 * so a cached entry can never keep a check fresh past its window. Failures are never cached.
 */
export async function loadObservations(env, { cache = null, fetchImpl, now = Date.now() } = {}) {
  const key = new Request(RAW_CACHE_KEY);
  const hit = cache && (await cache.match(key));
  if (hit) {
    try {
      const { fetchedAt, observations } = await hit.json();
      if (now - fetchedAt >= 0 && now - fetchedAt <= RAW_CACHE_MS) return { status: 'ok', observations };
    } catch { /* unreadable entry: fetch again */ }
  }
  const got = await fetchObservations(env, { fetchImpl });
  if (cache && got.status === 'ok') {
    await cache.put(key, new Response(JSON.stringify({ fetchedAt: now, observations: got.observations }), {
      headers: { 'cache-control': `max-age=${RAW_CACHE_MS / 1000}` },
    }));
  }
  return got;
}

/** Returns the evaluated body for GET /v1/status. The Worker sends it with cache-control: no-store. */
export async function getStatus(env, opts = {}) {
  const now = opts.now ?? Date.now();
  const { status, observations } = await loadObservations(env, { ...opts, now });
  // The clock is read again after the fetch: an observation made during it must not look younger than it is.
  return evaluateStatus(observations, status, opts.now ?? Date.now());
}
