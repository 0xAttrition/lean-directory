// Streamed request-body cap (PLAN.md "Input-Size Contract", REVIEW.astra.md finding 9).
// Counts bytes as they arrive, so a chunked body with no Content-Length still stops at the cap.
// Accepts a Fetch `Request` (Worker) or a Node `IncomingMessage` (dev-server.mjs).

export const DEFAULT_MAX_BODY_BYTES = 64 * 1024;
export const DEFAULT_MAX_JSON_DEPTH = 32;

function headerValue(request, name) {
  const h = request.headers;
  if (!h) return null;
  return typeof h.get === 'function' ? h.get(name) : (h[name] ?? null);
}

async function* chunksOf(request) {
  const body = request.body !== undefined && typeof request.on !== 'function' ? request.body : request;
  if (!body) return;
  if (typeof body.getReader === 'function') {
    const reader = body.getReader();
    try {
      for (;;) {
        const { done, value } = await reader.read();
        if (done) return;
        yield value;
      }
    } finally {
      reader.cancel().catch(() => {});
    }
  }
  for await (const chunk of body) yield typeof chunk === 'string' ? new TextEncoder().encode(chunk) : chunk;
}

/** -> { ok: true, bytes: Uint8Array } | { ok: false, status: 413, error } */
export async function readBodyLimited(request, maxBytes = DEFAULT_MAX_BODY_BYTES) {
  const tooLarge = { ok: false, status: 413, error: `Request body exceeds ${maxBytes} bytes` };
  const declared = Number(headerValue(request, 'content-length'));
  if (Number.isFinite(declared) && declared > maxBytes) return tooLarge;

  const parts = [];
  let total = 0;
  for await (const chunk of chunksOf(request)) {
    total += chunk.byteLength;
    if (total > maxBytes) return tooLarge; // generator `finally` cancels the stream
    parts.push(chunk);
  }
  const bytes = new Uint8Array(total);
  let offset = 0;
  for (const p of parts) {
    bytes.set(p, offset);
    offset += p.byteLength;
  }
  return { ok: true, bytes };
}

function depthWithin(value, maxDepth) {
  const stack = [[value, 1]];
  while (stack.length) {
    const [v, d] = stack.pop();
    if (v === null || typeof v !== 'object') continue;
    if (d > maxDepth) return false;
    for (const child of Object.values(v)) stack.push([child, d + 1]);
  }
  return true;
}

/** -> { ok: true, value } | { ok: false, status: 413 | 400, error } */
export async function readJsonLimited(
  request,
  { maxBytes = DEFAULT_MAX_BODY_BYTES, maxDepth = DEFAULT_MAX_JSON_DEPTH } = {}
) {
  const read = await readBodyLimited(request, maxBytes);
  if (!read.ok) return read;
  let value;
  try {
    value = JSON.parse(new TextDecoder('utf-8', { fatal: true }).decode(read.bytes));
  } catch {
    return { ok: false, status: 400, error: 'Invalid JSON body' };
  }
  if (!depthWithin(value, maxDepth)) {
    return { ok: false, status: 400, error: `JSON nesting exceeds depth ${maxDepth}` };
  }
  return { ok: true, value };
}
