// A1: prebuilt prove image. No digest is pinned yet, so everything here runs offline against stubs.
import assert from 'node:assert/strict';
import fs from 'node:fs';
import path from 'node:path';
import test from 'node:test';
import { fileURLToPath } from 'node:url';
import { parseArgs } from '../bin/prove.mjs';
import { doctor, setup } from '../src/index.mjs';
import { IMAGE, imageDigest, imageFor, isPinned, LOCAL_IMAGE, PREBUILT_IMAGE_DIGEST } from '../src/runner.mjs';

const HERE = path.dirname(fileURLToPath(import.meta.url));
const ROOT = path.join(HERE, '..', '..', '..');
const DIGEST = `sha256:${'ab'.repeat(32)}`;
const PINNED = `ghcr.io/kaylum54/leansvm-prove@${DIGEST}`;

test('IMAGE: local tag while no digest is pinned, the GHCR digest once pinned, env always wins', () => {
  // Catches: a pinned digest ignored, or LEANSVM_PROVE_IMAGE no longer overriding it.
  assert.match(PREBUILT_IMAGE_DIGEST, /^sha256:[0-9a-f]{64}$/);
  assert.equal(imageFor(null, {}), LOCAL_IMAGE);
  assert.equal(imageFor(DIGEST, {}), PINNED);
  assert.equal(imageFor(DIGEST, { LEANSVM_PROVE_IMAGE: 'mine:1' }), 'mine:1');
  assert.equal(isPinned(PINNED), true);
  assert.equal(isPinned(LOCAL_IMAGE), false);
  assert.equal(isPinned('ghcr.io/x@sha256:abc'), false);
});

/** setup() with a recording docker stub; returns [exit, calls]. */
function setupCalls(opts) {
  const calls = [];
  const exit = setup({ runner: 'docker', ...opts, spawn: (cmd, args, o) => { calls.push({ cmd, args, o }); return { status: 0 }; } });
  return [exit, calls];
}

test('setup builds locally when nothing is pinned and pulls the digest when it is', () => {
  // Catches: a pinned image still being rebuilt for 41 minutes, or an unpinned one pulled from nowhere.
  const [e1, local] = setupCalls({ target: LOCAL_IMAGE });
  assert.equal(e1, 0);
  assert.deepEqual(local.map((c) => c.args.slice(0, 1).concat(c.args.slice(3, 5))), [['build', '-t', LOCAL_IMAGE]]);
  const [, pinned] = setupCalls({ target: PINNED });
  assert.deepEqual(pinned.map((c) => c.args), [['pull', PINNED]]);
});

test('setup --image pulls the given ref and never tags to a digest reference', () => {
  // Catches: `docker tag <ref> <repo>@sha256:...`, which Docker rejects.
  const [, toLocal] = setupCalls({ target: LOCAL_IMAGE, image: 'registry.example/prove:1' });
  assert.deepEqual(toLocal.map((c) => c.args), [['pull', 'registry.example/prove:1'], ['tag', 'registry.example/prove:1', LOCAL_IMAGE]]);
  const [, toPinned] = setupCalls({ target: PINNED, image: 'registry.example/prove:1' });
  assert.deepEqual(toPinned.map((c) => c.args), [['pull', 'registry.example/prove:1']]);
  for (const c of [...toLocal, ...toPinned]) if (c.args[0] === 'tag') assert.doesNotMatch(c.args.at(-1), /@sha256:/);
});

test('--image with shell characters reaches docker as one argv element without a shell', () => {
  // Catches: the image ref interpolated into a shell command.
  const ref = 'x;touch /tmp/pwned $(id) `id`';
  const o = parseArgs(['setup', '--runner', 'docker', '--image', ref]);
  const [, calls] = setupCalls({ target: LOCAL_IMAGE, image: o.image });
  assert.deepEqual(calls[0].args, ['pull', ref]);
  for (const c of calls) assert.notEqual(c.o?.shell, true);
});

test('imageDigest records the digest reference when pinned and the image id otherwise', () => {
  // Catches: the receipt recording a bare local id for a pulled, pinned image (or a pinned ref that is not present).
  const exec = (status) => () => ({ status, out: 'sha256:1111\n' });
  assert.equal(imageDigest(PINNED, exec(0)), PINNED);
  assert.equal(imageDigest(LOCAL_IMAGE, exec(0)), 'sha256:1111');
  assert.equal(imageDigest(PINNED, exec(1)), null);
  assert.equal(IMAGE, process.env.LEANSVM_PROVE_IMAGE ?? `ghcr.io/kaylum54/leansvm-prove@${PREBUILT_IMAGE_DIGEST}`);
});

test('doctor says no prebuilt image is pinned yet, and names it once pinned', () => {
  // Catches: doctor implying a published image exists before Kay publishes one.
  const probe = { bash: () => ({ status: 1, out: '' }), exec: () => ({ status: 1, out: '' }) };
  assert.match(doctor({ probe, digest: null }).text, /^prebuilt image: no prebuilt image pinned yet; setup --runner docker builds leansvm-prove:bdd300b locally$/m);
  assert.match(doctor({ probe, digest: DIGEST }).text, new RegExp(`^prebuilt image: ${PINNED.replace(/[.@]/g, '\\$&')}$`, 'm'));
});

const workflow = (f) => fs.readFileSync(path.join(ROOT, '.github', 'workflows', f), 'utf8').replace(/\r\n/g, '\n');

test('the publish workflow runs only by hand, smoke-tests with no network, and prints the digest', () => {
  // Catches: an automatic trigger publishing an image nobody reviewed.
  const w = workflow('publish-prove-image.yml');
  const on = /^on:\n((?: {2}.*\n)+)/m.exec(w)[1];
  assert.match(on, /^ {2}workflow_dispatch:/m);
  assert.doesNotMatch(on, /push:|pull_request|schedule:|workflow_run|release:/);
  assert.match(w, /packages: write/);
  assert.match(w, /docker run --rm --network none/);
  assert.match(w, /PREBUILT_IMAGE_DIGEST/);
});

test('prove.yml tests the image it just built, not a pinned published one', () => {
  // Catches: CI building the Dockerfile but running prove against the GHCR digest once one is pinned.
  const w = workflow('prove.yml');
  assert.match(w, /LEANSVM_PROVE_IMAGE: leansvm-prove:bdd300b/);
  assert.match(w, /docker build -f packages\/prove\/docker\/Dockerfile\.aeneas -t leansvm-prove:bdd300b/);
  assert.match(w, /node --test --test-concurrency=1 "packages\/prove\/test\/\*\.test\.mjs"/);
});
