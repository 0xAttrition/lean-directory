// Shared by the live prove tests. Not a test file itself (the test glob is `test/*.test.mjs`).
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { discoverCrate, stageCrate } from '../src/discover.mjs';
import { DEFAULT_SPEC_DIRS } from '../src/index.mjs';
import { detectRunner, llbcFile, runCheck, runTranslate } from '../src/runner.mjs';

/** Translate and check without the host-side proof lint, to show the Lean-side checks hold on their own. */
export function checkWithoutHostLint(crateDir, obligations, proofs, specFile) {
  const runner = detectRunner();
  const stage = fs.mkdtempSync(path.join(os.tmpdir(), 'prove-test-'));
  const crate = discoverCrate(crateDir);
  const { targetRel, stagedCrates } = stageCrate(crate, path.join(stage, 'crate'));
  fs.mkdirSync(path.join(stage, 'llbc'));
  fs.writeFileSync(path.join(stage, 'obligations.json'), JSON.stringify(obligations));
  const llbc = llbcFile(crate.name);
  const t = runTranslate(runner, { stage, features: [], defaultFeatures: true, llbc, targetRel, includes: stagedCrates.slice(1).map((c) => c.name.replace(/-/g, '_')) });
  assert.equal(t.status, 0, t.out.slice(-2000));
  return runCheck(runner, { stage, llbcName: llbc, specs: DEFAULT_SPEC_DIRS, proofs, specFile }).result;
}
