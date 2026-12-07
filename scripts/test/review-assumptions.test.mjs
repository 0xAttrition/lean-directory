// Adversarial review of the study pipeline's assumption checks (REVIEW-seal-model.md).
import { test } from 'node:test';
import assert from 'node:assert/strict';
import fs from 'node:fs';
import os from 'node:os';
import path from 'node:path';
import { checkKeptAssumptions } from '../build-studies.mjs';

// S3. checkKeptAssumptions returns early when the receipts dir is missing, though the run says receiptsKept.
// A run JSON whose proven result dropped `assumes` (and whose receipts were never committed) builds a page
// saying "Returns on every input." with no contract or model, and links to receipts that 404.
test('S3: a run that says receiptsKept but has no receipts dir is refused', () => {
  const gone = path.join(fs.mkdtempSync(path.join(os.tmpdir(), 'studies-review-')), 'receipts', 'r1');
  const run = { id: 'r1', receiptsKept: true, results: [{ function: 'sig::verify', status: 'proven', theorem: 'T', axioms: [] }] };
  assert.throws(() => checkKeptAssumptions('s', run, gone));
});
