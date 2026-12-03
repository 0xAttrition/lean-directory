// Builds packages/cli/npm/, the lean-solana package for npm: the CLI plus the registry modules it imports, bundled so it runs outside this repo.
// Usage: node packages/cli/pack.mjs, then from packages/cli/npm: npm publish
import { cpSync, existsSync, mkdirSync, readdirSync, readFileSync, rmSync, writeFileSync } from 'node:fs';
import { resolve } from 'node:path';

const here = import.meta.dirname;
const root = resolve(here, '../..');
const out = resolve(here, 'npm');
const src = JSON.parse(readFileSync(resolve(here, 'package.json'), 'utf8'));

// empty the folder rather than delete it: Windows refuses to delete a folder a shell is sitting in
if (existsSync(out)) for (const f of readdirSync(out)) rmSync(resolve(out, f), { recursive: true, force: true });
mkdirSync(resolve(out, 'bin'), { recursive: true });
mkdirSync(resolve(out, 'registry'));
for (const f of ['index.mjs', 'templates.mjs']) cpSync(resolve(root, 'registry', f), resolve(out, 'registry', f));
const bin = readFileSync(resolve(here, 'bin/leansvm.mjs'), 'utf8').replaceAll("'../../../registry/", "'../registry/");
if (bin.includes('../../../')) throw new Error('bin still imports outside the package');
writeFileSync(resolve(out, 'bin/lean-solana.mjs'), bin);
cpSync(resolve(root, 'LICENSE'), resolve(out, 'LICENSE'));

writeFileSync(resolve(out, 'package.json'), JSON.stringify({
  name: 'lean-solana',
  version: src.version,
  description: 'CLI for Lean Directory, the permissionless API for Lean on Solana: scaffold a Lean 4 project pinned to kernel-checked Solana libraries.',
  license: src.license,
  type: 'module',
  bin: { 'lean-solana': 'bin/lean-solana.mjs' },
  files: ['bin', 'registry', 'LICENSE', 'README.md'],
  engines: src.engines,
  homepage: 'https://lean.directory',
  repository: { type: 'git', url: 'git+https://github.com/kaylum54/lean-directory.git', directory: 'packages/cli' },
  bugs: 'https://github.com/kaylum54/lean-directory/issues',
  keywords: ['lean', 'lean4', 'solana', 'formal-verification'],
}, null, 2) + '\n');

writeFileSync(resolve(out, 'README.md'), `# lean-solana

The CLI for [Lean Directory](https://lean.directory), the permissionless API for Lean on Solana.

\`\`\`sh
npx lean-solana init full     # writes a Lean 4 project pinned to the 5 core libraries
npx lean-solana list          # every tool in the registry
npx lean-solana verify svm-model
npx lean-solana diff vault-specs
\`\`\`

Templates: svm-model, borsh-lean, mint-proof, vault-specs, agent-guard, full. Pass \`--api https://lean.directory\` to fetch the starter from the live API instead of the bundled registry.

Lean Directory is independent and not affiliated with the Lean FRO or the Solana Foundation.
`);
console.log('npm package built at', out);
