// Astra F2 (ops/strategy/2026-12-09-verify): verify --help prints help, with no upstream request.
import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';
import { pathToFileURL } from 'node:url';

const CLI = resolve(import.meta.dirname, '../bin/leansvm.mjs');

for (const flag of ['--help', '-h']) {
  test(`Astra F2: verify ${flag} exits 0 with the usage`, () => {
    const r = spawnSync(process.execPath, [CLI, 'verify', flag], { encoding: 'utf8' });
    assert.equal(r.status, 0, r.stderr);
    assert.match(r.stdout, /lean-solana verify/);
  });
}

// Sol r2 2 (ops/strategy/2026-12-09-verify-r2): configured endpoints serve only their configured cluster.
test('Sol r2 2: --cluster devnet does not read the configured mainnet endpoints', () => {
  const cli = pathToFileURL(CLI).href;
  const fixtures = pathToFileURL(resolve(import.meta.dirname, '../../../apps/workbench/test/fake-chain.mjs')).href;
  const child = `
    import { fakeChain, upgradeable, TOURNAMENT, TOURNAMENT_PD } from ${JSON.stringify(fixtures)};
    process.env.SOLANA_CLUSTER = 'mainnet-beta';
    process.env.SOLANA_RPC_URL = 'https://mainnet.fixture.invalid/';
    process.env.OTTERSEC_VERIFY_API_URL = 'https://mainnet-provider.fixture.invalid';
    const mainnet = fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD) });
    const devnet = fakeChain();
    globalThis.fetch = (url, init) => String(url).includes('mainnet') ? mainnet.fetchImpl(url, init) : devnet.fetchImpl(url, init);
    process.argv = ['node', 'lean-solana', 'verify', TOURNAMENT, '--cluster', 'devnet', '--json'];
    await import(${JSON.stringify(cli)});
  `;
  const r = spawnSync(process.execPath, ['--input-type=module', '-'], { input: child, encoding: 'utf8' });
  assert.equal(r.status, 0, r.stderr);
  const report = JSON.parse(r.stdout);
  assert.equal(report.cluster, 'devnet');
  assert.equal(report.state, 'not-found', 'program exists only on the mocked mainnet endpoint');
});

test('Follow-up: program --cluster devnet does not read the configured mainnet endpoints', () => {
  const cli = pathToFileURL(CLI).href;
  const fixtures = pathToFileURL(resolve(import.meta.dirname, '../../../apps/workbench/test/fake-chain.mjs')).href;
  const child = `
    import { fakeChain, upgradeable, TOURNAMENT, TOURNAMENT_PD } from ${JSON.stringify(fixtures)};
    process.env.SOLANA_CLUSTER = 'mainnet-beta';
    process.env.SOLANA_RPC_URL = 'https://mainnet.fixture.invalid/';
    process.env.OTTERSEC_VERIFY_API_URL = 'https://mainnet-provider.fixture.invalid';
    const mainnet = fakeChain({ accounts: upgradeable(TOURNAMENT, TOURNAMENT_PD) });
    const devnet = fakeChain();
    globalThis.fetch = (url, init) => String(url).includes('mainnet') ? mainnet.fetchImpl(url, init) : devnet.fetchImpl(url, init);
    process.argv = ['node', 'lean-solana', 'program', TOURNAMENT, '--cluster', 'devnet'];
    await import(${JSON.stringify(cli)});
  `;
  const r = spawnSync(process.execPath, ['--input-type=module', '-'], { input: child, encoding: 'utf8' });
  assert.equal(r.status, 0, r.stderr);
  const body = JSON.parse(r.stdout);
  assert.equal(body.cluster, 'devnet');
  assert.equal(body.upgradeAuthority.exists, false, 'program exists only on the mocked mainnet endpoint');
});
