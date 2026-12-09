import test from 'node:test';
import assert from 'node:assert/strict';
import worker from '../src/worker.mjs';
import { REGISTRY } from '../../../registry/index.mjs';

const get = (path, headers = {}) => worker.fetch(new Request(`https://lean.directory${path}`, { headers }), {});

test('every registry tool has a page with its slug, summary and an X card', async () => {
  for (const t of REGISTRY.tools) {
    const res = await get(`/tools/${t.slug}`);
    assert.equal(res.status, 200, t.slug);
    const html = await res.text();
    assert.match(html, /twitter:card/);
    assert.ok(html.includes(`/tools/${t.slug}`), t.slug);
    assert.ok(!/>(undefined|NaN|null)<|"(undefined|NaN)"/.test(html), t.slug);
  }
});

test('page escapes registry text', async () => {
  const html = await (await get('/tools/percolator-lean')).text();
  assert.ok(!/<script>/i.test(html.replace(/<script src="\/theme\.js"><\/script>/, '')));
});

test('a browser opening /v1/tools/:slug is sent to the page; scripts and ?format=json get JSON', async () => {
  const nav = await get('/v1/tools/percolator-lean', { 'sec-fetch-dest': 'document' });
  assert.equal(nav.status, 302);
  assert.equal(nav.headers.get('location'), 'https://lean.directory/tools/percolator-lean');
  const bot = await get('/v1/tools/percolator-lean', { 'user-agent': 'Twitterbot/1.0' });
  assert.equal(bot.status, 302);
  const api = await get('/v1/tools/percolator-lean');
  assert.equal(api.status, 200);
  assert.equal((await api.json()).tool.slug, 'percolator-lean');
  const forced = await get('/v1/tools/percolator-lean?format=json', { 'sec-fetch-dest': 'document' });
  assert.equal(forced.status, 200);
  const verify = await get('/v1/tools/percolator-lean/verify', { 'sec-fetch-dest': 'document' });
  assert.equal(verify.status, 200);
});

test('a non-Lean tool (lakeRequire is a "#" note) gets no lakefile block and points at its README', async () => {
  const html = await (await get('/tools/aeneas')).text();
  assert.ok(!html.includes('lakefile.toml'));
  assert.ok(!html.includes('run <code>lake build</code>'));
  assert.ok(html.includes('Lean Directory lists this tool from its GitHub repository and has not built it. Follow its README to build it.'));
  assert.ok(html.includes('git clone https://github.com/AeneasVerif/aeneas.git'));
});

test('a kernel check with no CI run says it was checked locally', async () => {
  const html = await (await get('/tools/percolator-lean')).text();
  assert.ok(html.includes('Checked locally; no public CI run.'));
  const withRun = await (await get('/tools/hedgehog-lean')).text();
  assert.ok(!withRun.includes('Checked locally'));
  assert.ok(withRun.includes('The CI run that checked it'));
});

test('a third-party kernel check is labelled apart from Core: builds, checked by us, not reviewed', async () => {
  const eco = await (await get('/tools/hedgehog-lean')).text();
  assert.ok(eco.includes('Builds; kernel check by us'));
  assert.ok(eco.includes('third-party, not reviewed'));
  assert.ok(!eco.includes('Kernel check passed'));
  const core = await (await get('/tools/svm-model')).text();
  assert.ok(core.includes('Kernel check passed'));
  assert.ok(!core.includes('not reviewed'));
});
