// Astra F2 (ops/strategy/2026-12-09-verify): verify --help prints help, with no upstream request.
import test from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { resolve } from 'node:path';

const CLI = resolve(import.meta.dirname, '../bin/leansvm.mjs');

for (const flag of ['--help', '-h']) {
  test(`Astra F2: verify ${flag} exits 0 with the usage`, () => {
    const r = spawnSync(process.execPath, [CLI, 'verify', flag], { encoding: 'utf8' });
    assert.equal(r.status, 0, r.stderr);
    assert.match(r.stdout, /lean-solana verify/);
  });
}
