// Anonymous usage counting into Workers Analytics Engine (binding USAGE).
// Stored per request: route template, method, client kind, referrer host, country, one detail (tool slug or MCP tool),
// status and duration. Never stored: IP, cookies, full user agent, query strings, request bodies.

/** Collapse a path to its route template plus the one variable part worth counting. */
export function routeOf(path) {
  const m = path.match(/^\/v1\/(tools|mint|programs|verify)\/([^/]+)(\/[^/]+)?$/);
  if (m) {
    let detail;
    try { detail = decodeURIComponent(m[2]); } catch { detail = m[2]; } // malformed encoding is counted raw; the router answers 400
    return { route: `/v1/${m[1]}/:id${m[3] ?? ''}`, detail: detail.slice(0, 64) };
  }
  const study = path.match(/^\/(studies|case-studies)\/([a-z0-9-]+)\/?$/);
  if (study) return { route: `/${study[1]}/:slug`, detail: study[2] };
  return { route: path.length > 64 ? path.slice(0, 64) : path, detail: '' };
}

const KINDS = [
  ['agent', /claude|anthropic|openai|chatgpt|gpt|cursor|windsurf|cline|copilot|mcp|perplexity|gemini/i],
  ['bot', /bot|crawler|spider|slurp|facebookexternalhit|preview/i],
  ['cli', /^(curl|wget|node|undici|python|go-http|axios|httpie|lean-solana)/i],
  ['browser', /mozilla/i],
];
/** Bucket a user agent; the raw string is never stored. */
export const clientKind = (ua) => (ua ? KINDS.find(([, re]) => re.test(ua))?.[0] ?? 'other' : 'none');

/** Referrer host only, and only for other sites. */
export function refHost(referer, origin) {
  try {
    const h = new URL(referer).host;
    return h && h !== new URL(origin).host ? h.slice(0, 64) : '';
  } catch {
    return '';
  }
}

/** Assets: count HTML page views only, not CSS, JS or images. */
export const isPageView = (method, path) => method === 'GET' && (path.endsWith('/') || path.endsWith('.html') || !/\.[a-z0-9]+$/i.test(path));

/** The JSON-RPC method and tool name of an MCP request, read from a clone; null when not JSON or too large. */
export async function mcpCall(request) {
  if (request.method !== 'POST' || Number(request.headers.get('content-length') ?? 65537) > 65536) return null;
  try {
    const body = await request.clone().json();
    const one = Array.isArray(body) ? body[0] : body;
    return [one?.method, one?.params?.name].filter(Boolean).join(':').slice(0, 64) || null;
  } catch {
    return null;
  }
}

export function record(env, request, { route, detail, status, ms, kind }) {
  if (!env?.USAGE) return;
  const h = request.headers;
  env.USAGE.writeDataPoint({
    indexes: [route],
    blobs: [route, request.method, kind ?? clientKind(h.get('user-agent')), refHost(h.get('referer'), env.PUBLIC_ORIGIN ?? 'https://lean.directory'), request.cf?.country ?? '', detail ?? ''],
    doubles: [status, ms],
  });
}
