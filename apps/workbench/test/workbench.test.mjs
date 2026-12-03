import { describe, it } from 'node:test';
import assert from 'node:assert/strict';
import { readFileSync } from 'node:fs';
import { resolve } from 'node:path';
import { handleApiRequest } from '../src/worker.mjs';

const PUBLIC = resolve(import.meta.dirname, '..', 'public');

describe('LeanSVM Workbench API', () => {
  it('GET /api/health reports zero sorrys and positive theorem count', async () => {
    const res = await handleApiRequest(new Request('http://127.0.0.1/api/health'));
    assert.equal(res.status, 200);
    const body = await res.json();
    assert.equal(body.ok, true);
    assert.equal(body.packages, 5);
    assert.equal(body.sorrys, 0);
    assert.ok(body.theorems >= 120);
  });

  it('GET /api/packages returns 5 shipped core packages, vault mutations, and guard diffs', async () => {
    const res = await handleApiRequest(new Request('http://127.0.0.1/api/packages'));
    assert.equal(res.status, 200);
    const body = await res.json();
    assert.equal(body.packages.length, 5);
    assert.ok(body.vaultMutations.length >= 4);
    assert.ok(body.guardDiffs.length >= 3);
    assert.ok(body.mcpConfig?.mcpServers);
  });

  it('GET /api/inspect rejects malformed mint addresses cleanly', async () => {
    const res = await handleApiRequest(new Request('http://127.0.0.1/api/inspect?mint=bad'));
    assert.equal(res.status, 400);
    const body = await res.json();
    assert.equal(body.ok, false);
  });

  it('GET /api/inspect verifies a preset mint when RPC is unreachable via cached fallback', async () => {
    const offlineFetch = async () => { throw new Error('offline'); };
    const res = await handleApiRequest(
      new Request('http://127.0.0.1/api/inspect?mint=DezXAZ8z7PnrnRJjz3wXBoRgixCa6xjnB7YaB1pPB263'),
      {},
      { fetchImpl: offlineFetch },
    );
    assert.equal(res.status, 200);
    const body = await res.json();
    assert.equal(body.ok, true);
    assert.ok(body.leanSource.includes('theorem'));
    assert.ok(!body.leanSource.includes('sorry'));
  });

  it('POST /api/vault-check passes cleanly with 0 mutations and rejects exploit mutations', async () => {
    const cleanRes = await handleApiRequest(
      new Request('http://127.0.0.1/api/vault-check', {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ mutations: [] }),
      }),
    );
    const clean = await cleanRes.json();
    assert.equal(clean.verified, true);
    assert.equal(clean.activeBugs.length, 0);

    const mutRes = await handleApiRequest(
      new Request('http://127.0.0.1/api/vault-check', {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ mutations: ['skip_signer_check'] }),
      }),
    );
    const mut = await mutRes.json();
    assert.equal(mut.verified, false);
    assert.deepEqual(mut.activeBugs.map((b) => b.id), ['skip_signer_check']);
  });

  it('POST /api/guard-check validates money invariants', async () => {
    const res = await handleApiRequest(
      new Request('http://127.0.0.1/api/guard-check', {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify({
          poolLamports: '1000000000',
          weights: ['50', '50'],
          reserveLamports: '10000000',
          walletBalanceLamports: '2000000000',
          feeBps: 100,
          quotedPrice: '10050',
          poolPrice: '10000',
          maxSlippageBps: 100,
          nowSec: 2000,
          leaseUntilSec: 1000,
        }),
      }),
    );
    assert.equal(res.status, 200);
    const body = await res.json();
    assert.equal(body.ok, true);
  });

  it('POST /api/guard-scan flags float lamport math and passes clean BigInt code', async () => {
    const badRes = await handleApiRequest(
      new Request('http://127.0.0.1/api/guard-scan', {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ source: 'const lamports = amount * 1e9;', filename: 'payout.ts' }),
      }),
    );
    assert.equal(badRes.status, 200);
    const bad = await badRes.json();
    assert.equal(bad.ok, false);
    assert.ok(bad.findings.length >= 1);

    const goodRes = await handleApiRequest(
      new Request('http://127.0.0.1/api/guard-scan', {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify({ source: 'const lamports = 250_000_000n;', filename: 'safe.ts' }),
      }),
    );
    assert.equal(goodRes.status, 200);
    const good = await goodRes.json();
    assert.equal(good.ok, true);
  });

  it('POST /api/tx-policy enforces rent floor and tx cap', async () => {
    const res = await handleApiRequest(
      new Request('http://127.0.0.1/api/tx-policy', {
        method: 'POST',
        headers: { 'content-type': 'application/json' },
        body: JSON.stringify({
          amountLamports: '500000',
          maxTxLamports: '1000000000',
          rentFloorLamports: '890880',
          programId: '11111111111111111111111111111111',
          allowedPrograms: ['11111111111111111111111111111111'],
          dest: 'VaultA',
          withdrawTo: 'VaultA',
        }),
      }),
    );
    assert.equal(res.status, 200);
    const body = await res.json();
    assert.equal(body.ok, false);
  });

  it('GET /v1 and /v1/tools serve the permissionless versioned registry with CORS and real kernel receipts', async () => {
    const idxRes = await handleApiRequest(new Request('http://127.0.0.1/v1'));
    assert.equal(idxRes.status, 200);
    assert.equal(idxRes.headers.get('access-control-allow-origin'), '*');
    const idx = await idxRes.json();
    assert.equal(idx.apiVersion, 'v1');
    // counts follow the registry files, so a submission PR doesn't have to edit this test
    const ecoList = JSON.parse(readFileSync(resolve(import.meta.dirname, '../../../registry/ecosystem.json'), 'utf8'));
    assert.ok(idx.stats.coreTools >= 5);
    assert.equal(idx.stats.ecosystemTools, ecoList.length);
    assert.equal(idx.stats.totalTools, idx.stats.coreTools + ecoList.length);
    assert.ok(idx.stats.totalTheorems >= 120);
    assert.equal(idx.stats.totalSorrys, 0);

    const toolsRes = await handleApiRequest(new Request('http://127.0.0.1/v1/tools?tier=core'));
    const tools = await toolsRes.json();
    assert.equal(tools.count, 5);
    assert.ok(tools.tools.every((t) => t.verification.sorryCount === 0 && t.verification.sourceSha256.length === 64));

    const ecoRes = await handleApiRequest(new Request('http://127.0.0.1/v1/tools?tier=ecosystem'));
    const eco = await ecoRes.json();
    assert.equal(eco.count, 11);

    const verifyRes = await handleApiRequest(new Request('http://127.0.0.1/v1/tools/agent-guard/verify'));
    const ver = await verifyRes.json();
    assert.equal(ver.ok, true);
    assert.equal(ver.verification.theoremCount, 35);

    const initRes = await handleApiRequest(new Request('http://127.0.0.1/v1/init?template=vault-specs&name=demo-vault'));
    const init = await initRes.json();
    assert.equal(init.ok, true);
    assert.ok(init.files.some((f) => f.path === 'lakefile.toml'));
    assert.ok(init.files.some((f) => f.path === 'leansvm.lock.json'));

    const diffRes = await handleApiRequest(new Request('http://127.0.0.1/v1/diff/vault-specs?from=0.1.0&to=0.2.0'));
    const diff = await diffRes.json();
    assert.equal(diff.ok, true);
    assert.equal(diff.breaking, false);
  });
});

describe('UI-BAR.md and DESIGN.md static compliance', () => {
  const html = readFileSync(resolve(PUBLIC, 'index.html'), 'utf8');
  const css = readFileSync(resolve(PUBLIC, 'styles.css'), 'utf8');
  const js = readFileSync(resolve(PUBLIC, 'app.js'), 'utf8');
  const svg = readFileSync(resolve(PUBLIC, 'mark.svg'), 'utf8');

  it('uses zero banned fonts, zero pills, zero uppercase eyebrows, and zero native dialogs', () => {
    assert.ok(!/font-family[^;]*\b(Inter|Roboto|Arial)\b/i.test(css), 'Banned default font found');
    assert.ok(!/border-radius:\s*999/i.test(css), 'Banned pill radius found');
    assert.ok(!/text-transform:\s*uppercase/i.test(css), 'Banned uppercase eyebrow found');
    assert.ok(!/\b(alert|confirm|prompt)\s*\(/.test(js), 'Banned native dialog found');
    assert.ok(!/href="#"/.test(html), 'Dead # link found');
    assert.ok(!/coming soon/i.test(html), 'Banned coming soon text found');
  });

  it('keeps mark.svg purely geometric with zero text elements', () => {
    assert.ok(!/<text\b/i.test(svg), 'Logo mark must contain no text or letters');
  });
});
