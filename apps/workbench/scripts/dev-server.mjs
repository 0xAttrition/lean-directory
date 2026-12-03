// Local Node 24 dev server for LeanSVM Workbench (serves public/ + identical /api/* routes)
import http from 'node:http';
import { readFileSync, existsSync, readdirSync, statSync } from 'node:fs';
import { extname, join, resolve } from 'node:path';
import { handleApiRequest } from '../src/worker.mjs';

const ROOT = resolve(import.meta.dirname, '..', '..', '..');
const PUBLIC_DIR = resolve(import.meta.dirname, '..', 'public');
const PORT = Number(process.env.PORT || 4321);

const MIME = {
  '.html': 'text/html; charset=utf-8',
  '.css': 'text/css; charset=utf-8',
  '.js': 'application/javascript; charset=utf-8',
  '.mjs': 'application/javascript; charset=utf-8',
  '.svg': 'image/svg+xml',
  '.json': 'application/json; charset=utf-8',
  '.png': 'image/png',
};

function countTheoremsIn(relDir) {
  let n = 0;
  const dir = join(ROOT, relDir);
  if (!existsSync(dir)) return 0;
  const walk = (d) => {
    for (const entry of readdirSync(d)) {
      if (entry === '.lake' || entry === 'node_modules' || entry === 'mutations') continue;
      const p = join(d, entry);
      const st = statSync(p);
      if (st.isDirectory()) walk(p);
      else if (entry.endsWith('.lean')) {
        const src = readFileSync(p, 'utf8').replace(/\/-[\s\S]*?-\//g, '').replace(/--.*$/gm, '');
        const m = src.match(/^\s*(?:theorem|lemma)\s+/gm);
        if (m) n += m.length;
      }
    }
  };
  walk(dir);
  return n;
}

const theoremCounts = {
  mintProof: countTheoremsIn('packages/mint-proof'),
  agentGuard: countTheoremsIn('packages/agent-guard'),
  vaultSpecs: countTheoremsIn('packages/vault-specs'),
  borshLean: countTheoremsIn('packages/borsh-lean'),
  svmModel: countTheoremsIn('packages/svm-model'),
};

const server = http.createServer(async (req, res) => {
  const url = new URL(req.url || '/', `http://127.0.0.1:${PORT}`);

  if (url.pathname.startsWith('/api/') || url.pathname === '/v1' || url.pathname.startsWith('/v1/')) {
    const chunks = [];
    for await (const c of req) chunks.push(c);
    const body = chunks.length ? Buffer.concat(chunks) : undefined;
    const webReq = new Request(url.toString(), {
      method: req.method,
      headers: req.headers,
      body: req.method === 'GET' || req.method === 'HEAD' ? undefined : body,
    });
    const webRes = await handleApiRequest(webReq, process.env, { theoremCounts });
    res.writeHead(webRes.status, Object.fromEntries(webRes.headers.entries()));
    res.end(Buffer.from(await webRes.arrayBuffer()));
    return;
  }

  let filePath = join(PUBLIC_DIR, url.pathname === '/' ? 'index.html' : url.pathname.replace(/^\/+/, ''));
  if (!filePath.startsWith(PUBLIC_DIR) || !existsSync(filePath) || statSync(filePath).isDirectory()) {
    const notFound = join(PUBLIC_DIR, '404.html');
    if (existsSync(notFound)) {
      res.writeHead(404, { 'content-type': 'text/html; charset=utf-8' });
      res.end(readFileSync(notFound));
      return;
    }
    res.writeHead(404, { 'content-type': 'text/plain; charset=utf-8' });
    res.end('Not found');
    return;
  }
  const ext = extname(filePath);
  res.writeHead(200, { 'content-type': MIME[ext] || 'application/octet-stream' });
  res.end(readFileSync(filePath));
});

server.listen(PORT, '127.0.0.1', () => {
  console.log(`LeanSVM Workbench listening at http://127.0.0.1:${PORT} (theorems: ${JSON.stringify(theoremCounts)})`);
});
