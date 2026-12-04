// stdio transport (MCP 2025-06-18 basic/transports): one JSON-RPC message per line on stdin,
// one per line on stdout, nothing else on stdout. A line longer than maxFrameBytes is dropped
// without being buffered whole, and answered with an Invalid Request error.
import { handleJsonRpcPayload, makeContext, MAX_MESSAGE_BYTES } from './server.mjs';

/**
 * Serve MCP over a byte stream pair. Resolves when input ends and every reply is written.
 * opts: { env, fetchImpl, cache, entries, maxFrameBytes }
 */
export async function runStdio(input, output, opts = {}) {
  const maxFrameBytes = opts.maxFrameBytes ?? MAX_MESSAGE_BYTES;
  const ctx = makeContext(opts.env ?? {}, opts);
  const write = (msg) => output.write(`${JSON.stringify(msg)}\n`);
  let queue = Promise.resolve();
  const tooLarge = () => {
    queue = queue.then(() => write({ jsonrpc: '2.0', id: null, error: { code: -32600, message: `Message exceeds ${maxFrameBytes} bytes` } }));
  };
  const handleLine = (bytes) => {
    const text = bytes.toString('utf8').replace(/\r$/, '');
    if (!text.trim()) return;
    queue = queue.then(async () => {
      let msg;
      try {
        msg = JSON.parse(text);
      } catch {
        return write({ jsonrpc: '2.0', id: null, error: { code: -32700, message: 'Parse error' } });
      }
      const reply = await handleJsonRpcPayload(msg, ctx);
      if (reply != null) write(reply);
    }).catch(() => write({ jsonrpc: '2.0', id: null, error: { code: -32603, message: 'Internal error' } }));
  };

  let parts = [];
  let size = 0;
  let skipping = false; // inside an oversized line: discard until its newline
  for await (const chunk of input) {
    let buf = typeof chunk === 'string' ? Buffer.from(chunk) : chunk;
    let nl;
    while ((nl = buf.indexOf(0x0a)) !== -1) {
      if (!skipping && size + nl <= maxFrameBytes) handleLine(Buffer.concat([...parts, buf.subarray(0, nl)]));
      else if (!skipping) tooLarge();
      parts = [];
      size = 0;
      skipping = false;
      buf = buf.subarray(nl + 1);
    }
    if (skipping || !buf.length) continue;
    if (size + buf.length > maxFrameBytes) {
      tooLarge();
      parts = [];
      size = 0;
      skipping = true;
    } else {
      parts.push(buf);
      size += buf.length;
    }
  }
  if (!skipping && size) handleLine(Buffer.concat(parts)); // last line without a trailing newline
  await queue;
}
