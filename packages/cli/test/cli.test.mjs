import { describe, it } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { existsSync, mkdtempSync, readFileSync, rmSync } from 'node:fs';
import { tmpdir, homedir } from 'node:os';
import { join, resolve, delimiter } from 'node:path';

const CLI = resolve(import.meta.dirname, '..', 'bin', 'leansvm.mjs');
const ELAN_BIN = join(homedir(), '.elan', 'bin');
const ENV = {
  ...process.env,
  PATH: existsSync(ELAN_BIN) ? `${ELAN_BIN}${delimiter}${process.env.PATH}` : process.env.PATH,
};
const LAKE_BIN =
  process.platform === 'win32' && existsSync(join(ELAN_BIN, 'lake.exe'))
    ? join(ELAN_BIN, 'lake.exe')
    : 'lake';

function runCli(args, cwd) {
  return spawnSync(process.execPath, [CLI, ...args], { cwd, env: ENV, encoding: 'utf8' });
}

describe('@leansvm/cli (leansvm / lean-solana)', () => {
  it('lists all kernel-audited core and ecosystem tools with --json', () => {
    const r = runCli(['list', '--json']);
    assert.equal(r.status, 0, r.stderr);
    const data = JSON.parse(r.stdout);
    assert.equal(data.apiVersion, 'v1');
    assert.equal(data.stats.coreTools, 5);
    assert.equal(data.stats.ecosystemTools, JSON.parse(readFileSync(resolve(import.meta.dirname, '../../../registry/ecosystem.json'), 'utf8')).length);
    assert.equal(data.stats.totalTools, 16);
    assert.ok(data.stats.totalTheorems >= 120);
    assert.equal(data.stats.totalSorrys, 0);
    assert.equal(data.stats.totalCustomAxioms, 0);
  });

  it('prints machine-readable kernel verification receipt with verify <slug>', () => {
    const r = runCli(['verify', 'vault-specs', '--json']);
    assert.equal(r.status, 0, r.stderr);
    const data = JSON.parse(r.stdout);
    assert.equal(data.slug, 'vault-specs');
    assert.equal(data.verification.theoremCount, 28);
    assert.equal(data.verification.sorryCount, 0);
    assert.equal(data.verification.customAxiomCount, 0);
    assert.match(data.verification.sourceSha256, /^[0-9a-f]{64}$/);
  });

  it('prints upgrade diff and migration path with diff <slug>', () => {
    const r = runCli(['diff', 'mint-proof', '--from', '0.1.0', '--to', '0.2.0', '--json']);
    assert.equal(r.status, 0, r.stderr);
    const data = JSON.parse(r.stdout);
    assert.equal(data.ok, true);
    assert.equal(data.from, '0.1.0');
    assert.equal(data.to, '0.2.0');
    assert.equal(data.breaking, false);
    assert.ok(data.releases.length >= 1);
  });

  it('scaffolds all 6 templates (svm-model, borsh-lean, mint-proof, vault-specs, agent-guard, full) and compiles each with real lake build', () => {
    const scratch = mkdtempSync(join(tmpdir(), 'leansvm-cli-test-'));
    try {
      for (const tmpl of ['svm-model', 'borsh-lean', 'mint-proof', 'vault-specs', 'agent-guard', 'full']) {
        const dest = join(scratch, `starter-${tmpl}`);
        const initRes = runCli(['init', tmpl, '--dir', dest, '--name', `starter-${tmpl}`, '--json']);
        assert.equal(initRes.status, 0, `init ${tmpl} failed: ${initRes.stderr}`);
        const parsed = JSON.parse(initRes.stdout);
        assert.equal(parsed.ok, true);
        assert.ok(existsSync(join(dest, 'lakefile.toml')));
        assert.ok(existsSync(join(dest, 'lean-toolchain')));
        assert.ok(existsSync(join(dest, 'leansvm.lock.json')));

        const lock = JSON.parse(readFileSync(join(dest, 'leansvm.lock.json'), 'utf8'));
        assert.ok(lock.tools.length >= 1);
        assert.match(lock.registrySha256, /^[0-9a-f]{64}$/);

        const buildRes = spawnSync(LAKE_BIN, ['build'], { cwd: dest, env: ENV, encoding: 'utf8' });
        assert.equal(
          buildRes.status,
          0,
          `lake build failed for generated ${tmpl} starter:\n${buildRes.stderr}\n${buildRes.stdout}`
        );
      }
    } finally {
      rmSync(scratch, { recursive: true, force: true });
    }
  });
});
