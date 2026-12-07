import { test } from 'node:test';
import assert from 'node:assert/strict';
import { routeOf, clientKind, refHost, isPageView, mcpCall } from '../src/usage.mjs';
import worker from '../src/worker.mjs';

test('routes collapse to templates with one counted detail', () => {
  assert.deepEqual(routeOf('/v1/tools/lean-solana-kit'), { route: '/v1/tools/:id', detail: 'lean-solana-kit' });
  assert.deepEqual(routeOf('/v1/tools/svm-model/verify'), { route: '/v1/tools/:id/verify', detail: 'svm-model' });
  assert.deepEqual(routeOf('/studies/orca-whirlpools/'), { route: '/studies/:slug', detail: 'orca-whirlpools' });
  assert.deepEqual(routeOf('/v1/tools'), { route: '/v1/tools', detail: '' });
});

test('user agents are bucketed, never kept', () => {
  assert.equal(clientKind('Claude-User/1.0 (+https://anthropic.com)'), 'agent');
  assert.equal(clientKind('Mozilla/5.0 (Windows NT 10.0) Chrome/140'), 'browser');
  assert.equal(clientKind('curl/8.5.0'), 'cli');
  assert.equal(clientKind('Googlebot/2.1'), 'bot');
  assert.equal(clientKind(null), 'none');
});

test('referrer keeps only another site\'s host', () => {
  assert.equal(refHost('https://x.com/kaylumai/status/1?s=20', 'https://lean.directory'), 'x.com');
  assert.equal(refHost('https://lean.directory/studies/', 'https://lean.directory'), '');
  assert.equal(refHost('not a url', 'https://lean.directory'), '');
});

test('only HTML page views count among assets', () => {
  assert.ok(isPageView('GET', '/'));
  assert.ok(isPageView('GET', '/studies/orca-whirlpools/'));
  assert.ok(!isPageView('GET', '/styles.css'));
  assert.ok(!isPageView('POST', '/'));
});

test('MCP tool name is read from a clone and the original body stays readable', async () => {
  const req = new Request('https://lean.directory/mcp', { method: 'POST', headers: { 'content-length': '60' }, body: JSON.stringify({ jsonrpc: '2.0', id: 1, method: 'tools/call', params: { name: 'search_tools' } }) });
  assert.equal(await mcpCall(req), 'tools/call:search_tools');
  assert.equal((await req.json()).params.name, 'search_tools');
  assert.equal(await mcpCall(new Request('https://lean.directory/mcp', { method: 'POST', body: 'x' })), null);
});

test('the worker writes one anonymous data point per API call, and none without the binding', async () => {
  const points = [];
  const env = { USAGE: { writeDataPoint: (p) => points.push(p) }, PUBLIC_ORIGIN: 'https://lean.directory' };
  const res = await worker.fetch(new Request('https://lean.directory/v1/tools', { headers: { 'user-agent': 'curl/8', referer: 'https://x.com/a', 'cf-connecting-ip': '203.0.113.9' } }), env);
  assert.equal(res.status, 200);
  assert.equal(points.length, 1);
  assert.deepEqual(points[0].blobs.slice(0, 4), ['/v1/tools', 'GET', 'cli', 'x.com']);
  assert.ok(!JSON.stringify(points[0]).includes('203.0.113.9'));
  await worker.fetch(new Request('https://lean.directory/v1/tools'), {});
  assert.equal(points.length, 1);
});
