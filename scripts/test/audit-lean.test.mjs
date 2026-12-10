// The listing audit on the real toolchain (v4.36.0), on a small fixture built here. Skipped when elan's lake is missing.
import { after, before, describe, test } from 'node:test';
import assert from 'node:assert/strict';
import { spawnSync } from 'node:child_process';
import { cpSync, mkdirSync, mkdtempSync, rmSync, writeFileSync } from 'node:fs';
import { homedir, tmpdir } from 'node:os';
import { join } from 'node:path';
import { audit } from '../audit-listing.mjs';
import { verifyPackage } from '../build-registry.mjs';

const bin = (tool) => (process.platform === 'win32' ? join(homedir(), '.elan', 'bin', `${tool}.exe`) : tool);
const env = { ...process.env };
delete env.LEAN_PATH;
const run = (cmd, args, opts) => spawnSync(bin(cmd), args, { encoding: 'utf8', env, maxBuffer: 64 * 1024 * 1024, ...opts });
const noLake = run('lake', ['--version']).status !== 0;
const lib = (dir) => join(dir, '.lake', 'build', 'lib', 'lean');
const REV = '0123456789abcdef0123456789abcdef01234567';

const write = (dir, files) => {
  for (const [f, text] of Object.entries(files)) {
    mkdirSync(join(dir, f, '..'), { recursive: true });
    writeFileSync(join(dir, f), text);
  }
};

describe('audit on a real Lean build', { skip: noLake && 'no lake on this machine' }, () => {
  let tmp, poc, dep;
  /** The built-artifact layout verify-listing.yml uploads: the listing's build, each package's build, the manifest. */
  const artifact = (name, depDir, manifest) => {
    const out = join(tmp, name);
    cpSync(join(poc, 'lean-toolchain'), join(out, 'lean-toolchain'));
    cpSync(lib(poc), lib(out), { recursive: true });
    cpSync(lib(dep), join(out, '.lake', 'packages', depDir, '.lake', 'build', 'lib', 'lean'), { recursive: true });
    writeFileSync(join(out, 'lake-manifest.json'), JSON.stringify({ version: '1.1.0', packages: manifest }));
    return out;
  };
  const auditLogged = (dir) => {
    const outs = [];
    const res = audit(dir, (b, a, o) => {
      const r = spawnSync(b, a, o);
      outs.push({ args: a, out: `${r.stdout ?? ''}${r.stderr ?? ''}` });
      return r;
    });
    return { res, outs };
  };

  before(() => {
    tmp = mkdtempSync(join(tmpdir(), 'ld-audit-lean-'));
    dep = join(tmp, 'dep');
    poc = join(tmp, 'poc');
    write(dep, {
      'lean-toolchain': 'leanprover/lean4:v4.36.0\n',
      'lakefile.toml': 'name = "dep"\ndefaultTargets = ["Dep"]\n\n[[lean_lib]]\nname = "Dep"\n',
      'Dep.lean': 'theorem Dep.ok : True := trivial\ndef Dep.bad : Nat := sorry\n',
    });
    write(poc, {
      'lean-toolchain': 'leanprover/lean4:v4.36.0\n',
      // PocAttr is its own library: `leanchecker Poc` replays every Poc.* module in one process, which segfaults on
      // Windows v4.36 once one of them imports Lean.
      'lakefile.toml': 'name = "poc"\ndefaultTargets = ["Poc", "PocAttr"]\n\n[[require]]\nname = "dep"\npath = "../dep"\n\n[[lean_lib]]\nname = "Poc"\n\n[[lean_lib]]\nname = "PocAttr"\n',
      'Poc.lean': 'import Poc.Basic\nimport Poc.Init\n',
      'Poc/Basic.lean': 'import Dep\ntheorem Poc.good : True := Dep.ok\n',
      'Poc/Init.lean': 'initialize IO.println "LD-INIT-RAN"\n',
      'PocAttr.lean': 'import Lean\nregister_simp_attr ld_simp\nregister_label_attr ld_label\n',
    });
    const b = run('lake', ['build'], { cwd: poc });
    assert.equal(b.status, 0, b.stdout + b.stderr);
  });
  after(() => rmSync(tmp, { recursive: true, force: true }));

  test('control: a plain import runs the fixture\'s [init] IO.println', () => {
    const r = run('lean', ['--stdin'], { cwd: poc, input: 'import Poc.Init\n', env: { ...env, LEAN_PATH: lib(poc) } });
    assert.match(r.stdout, /LD-INIT-RAN/);
  });

  test('the audit inventories the [init] declaration without running it, and audits and replays the dependency', () => {
    const { res, outs } = auditLogged(artifact('untrusted', 'dep', [{ name: 'dep', type: 'git', url: 'https://github.com/x/dep', rev: REV }]));
    assert.equal(outs.some((o) => o.out.includes('LD-INIT-RAN')), false, outs.map((o) => o.out).join('\n---\n'));
    assert.equal(res.init.length, 1, JSON.stringify(res.init));
    assert.match(res.init[0], /initFn/);
    // attribute setup is still told apart from other [init] code with extensions unloaded
    assert.equal(res.attrs.length, 3, JSON.stringify(res.attrs));
    assert.ok(res.attrs.every((a) => a.includes('PocAttr')), JSON.stringify(res.attrs));
    // the dependency's unused sorry is found, and its module is replayed
    assert.deepEqual(res.bad, [{ theorem: 'Dep.bad', axiom: 'sorryAx' }]);
    assert.ok(res.replay.modules.includes('Dep'), JSON.stringify(res.replay.modules));
    assert.deepEqual(res.dependencies, ['dep']);
    assert.deepEqual(res.exempt, []);
    assert.equal(res.theorems, 1, 'only the listing\'s own theorems are counted');
    assert.equal(res.replay.ok, true);
    assert.equal(res.ok, false);
  });

  test('an allowlisted package pinned to an exact rev is trusted, not replayed, and named in the result', () => {
    const { res } = auditLogged(artifact('trusted', 'batteries', [{ name: 'batteries', type: 'git', url: 'https://github.com/leanprover-community/batteries', rev: REV }]));
    assert.deepEqual(res.bad, []);
    assert.equal(res.replay.modules.includes('Dep'), false, JSON.stringify(res.replay.modules));
    assert.deepEqual(res.exempt, [{ name: 'batteries', rev: REV }]);
    assert.deepEqual(res.dependencies, []);
  });

  test('a module that resolves in two folders fails, so no copy can stand in for a trusted one', () => {
    const dir = artifact('shadowed', 'batteries', [{ name: 'batteries', type: 'git', url: 'https://github.com/leanprover-community/batteries', rev: REV }]);
    cpSync(join(lib(dep), 'Dep.olean'), join(lib(dir), 'Dep.olean'));
    const { res } = auditLogged(dir);
    assert.deepEqual(res.dup, ['Dep']);
    assert.equal(res.ok, false);
  });

  // Open item 3: core verification applies the same declaration policy, so a core library with [init] code is refused
  // even though its source has no sorry or axiom and every theorem's #print axioms is clean.
  test('core verification refuses regular and builtin [init] code', () => {
    const core = join(tmp, 'core');
    write(core, {
      'lean-toolchain': 'leanprover/lean4:v4.36.0\n',
      'lakefile.toml': 'name = "core"\ndefaultTargets = ["Core"]\n\n[[lean_lib]]\nname = "Core"\n',
      'Core.lean': 'import Core.Init\nimport Core.Builtin\ntheorem Core.t : True := trivial\n',
      'Core/Init.lean': 'initialize IO.println "LD-CORE-INIT"\n',
      'Core/Builtin.lean': 'builtin_initialize IO.println "LD-CORE-BUILTIN"\n',
    });
    assert.throws(() => verifyPackage({ slug: 'core-fixture', repository: { path: core }, lean: { rootModule: 'Core' } }), (e) => {
      assert.match(e.message, /core-fixture/);
      assert.match(e.message, /Core\.Init/);
      assert.match(e.message, /Core\.Builtin/);
      return true;
    });
  });
});
