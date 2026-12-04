#!/usr/bin/env node
import { mkdirSync, writeFileSync, existsSync, readFileSync } from 'node:fs';
import { dirname, join, resolve } from 'node:path';
import { homedir } from 'node:os';
import { spawnSync } from 'node:child_process';
import { fileURLToPath } from 'node:url';
import { REGISTRY } from '../../../registry/index.mjs';
import { VALID_TEMPLATES, buildStarterProject, buildToolDiff } from '../../../registry/templates.mjs';

// In the repo the CLI's package.json is packages/cli/package.json; in the npm tarball it is the root one.
const CLI_VERSION = JSON.parse(readFileSync(['../package.json', '../../../package.json'].map((p) => new URL(p, import.meta.url)).find((u) => existsSync(u)), 'utf8')).version;

function parseArgs(argv) {
  const pos = [];
  const flags = {};
  for (let i = 0; i < argv.length; i++) {
    const a = argv[i];
    if (a.startsWith('--')) {
      const key = a.slice(2);
      const next = argv[i + 1];
      if (!next || next.startsWith('--')) {
        flags[key] = true;
      } else {
        flags[key] = next;
        i++;
      }
    } else {
      pos.push(a);
    }
  }
  return { pos, flags };
}

function printHelp() {
  console.log(`lean-solana v${CLI_VERSION} — ${REGISTRY.tagline}

Usage:
  lean-solana init [template] [--dir <path>] [--name <pkg>] [--api <url>] [--force]
      Templates: ${VALID_TEMPLATES.join(' | ')} (default: full)
  lean-solana list [--tier core|ecosystem] [--category <cat>] [--json]
  lean-solana verify <slug> [--json]
  lean-solana diff <slug> [--from <ver>] [--to <ver>] [--json]
  lean-solana doctor
      Checks Node, elan, lean and lake, and prints how to install what's missing
  lean-solana prove <crate-dir> --spec <family.function[,...]> [--json]   (also: prove doctor | prove setup)
      Checks that plain-Rust logic functions refine a Lean Directory spec (Charon, Aeneas, Lean kernel)
  lean-solana audit-annotations <dir> [--json]
  lean-solana mint <address|USDC|BONK|JUP|WIF> [--json] [--rpc <url>] [--fee-config <addr>] [--emit-lean <path>] [--verify]
      Live SPL Token / Token-2022 mint facts and flags over RPC (default public mainnet)
  lean-solana program <programId> [--cluster mainnet-beta|devnet]
      (SOLANA_RPC_URL overrides the public RPC endpoint) Program status: CI-reproduced proof attestation, live bytecode hash, upgrade authority, OtterSec build
  lean-solana firewall <base64-tx> [--json] [--request <file>] [--balance <lamports>] [--max-outflow <lamports>]
      Pre-sign check of top-level instructions only; runs locally, no RPC
  lean-solana mcp
      MCP server over stdio (registry, mint, program and transaction tools)
`);
}

const here = (rel) => new URL(rel, import.meta.url);

/** Subcommands that live in other packages; argv is everything after the subcommand name. */
const DELEGATED = {
  prove: async (argv) => (await import(here('../../prove/bin/prove.mjs'))).main(argv),
  'audit-annotations': async (argv) => (await import(here('../../prove/bin/prove.mjs'))).main(['audit-annotations', ...argv]),
  firewall: async (argv) => (await import(here('../../agent-guard/bin/agent-guard.mjs'))).cmdFirewall(argv),
  // mint-proof's CLI parses process.argv itself, so it runs as a child process.
  mint: async (argv) =>
    spawnSync(process.execPath, [fileURLToPath(here('../../mint-proof/bin/cli.mjs')), ...argv], { stdio: 'inherit' }).status ?? 1,
  mcp: async (argv) => {
    if (argv.length) {
      console.error(`lean-solana mcp takes no arguments (got ${argv[0]})`);
      return 1;
    }
    const [{ runStdio }, { PROGRAMS_INDEX }] = await Promise.all([
      import(here('../../mcp/src/index.mjs')),
      import(here('../../../registry/programs.index.mjs')),
    ]);
    await runStdio(process.stdin, process.stdout, { env: process.env, entries: PROGRAMS_INDEX.entries });
    return 0;
  },
  program: async (argv) => {
    const { pos, flags } = parseArgs(argv);
    const unknown = Object.keys(flags).find((k) => k !== 'cluster');
    const bad = unknown ? `unknown option --${unknown}`
      : 'cluster' in flags && !['mainnet-beta', 'devnet'].includes(flags.cluster) ? '--cluster needs mainnet-beta or devnet'
      : pos.length !== 1 ? 'expected exactly one program ID' : null;
    if (bad) {
      console.error(`${bad}\nUsage: lean-solana program <programId> [--cluster mainnet-beta|devnet]`);
      return 1;
    }
    const [{ getProgramStatus }, { PROGRAMS_INDEX }] = await Promise.all([
      import(here('../../../registry/programs-client.mjs')),
      import(here('../../../registry/programs.index.mjs')),
    ]);
    const cluster = typeof flags.cluster === 'string' ? flags.cluster : 'mainnet-beta';
    const { httpStatus, body } = await getProgramStatus({
      programId: pos[0],
      cluster,
      entries: PROGRAMS_INDEX.entries,
      fetchImpl: fetch,
      // getProgramStatus reports provider-unavailable without an RPC URL, so default to the public endpoint
      rpcUrl: process.env.SOLANA_RPC_URL || `https://api.${cluster === 'devnet' ? 'devnet' : 'mainnet-beta'}.solana.com`,
    });
    console.log(JSON.stringify(body, null, 2));
    return httpStatus === 200 ? 0 : 1;
  },
};

async function fetchOrLocalInit({ template, projectName, apiUrl }) {
  if (apiUrl) {
    // accept the base URL with or without /v1, as the README shows both
    const endpoint = `${apiUrl.replace(/\/+$/, '').replace(/\/v1$/, '')}/v1/init?template=${encodeURIComponent(template)}&name=${encodeURIComponent(projectName)}`;
    const res = await fetch(endpoint);
    const data = await res.json();
    if (!res.ok || !data.ok) {
      throw new Error(data.error || `API request failed (${res.status})`);
    }
    return { ...data, source: endpoint };
  }
  const local = buildStarterProject({ template, projectName });
  if (!local.ok) throw new Error(local.error);
  return { ...local, source: 'bundled-registry' };
}

// Lean comes from elan; a fresh install only reaches PATH in a new terminal, so also look in ~/.elan/bin.
function findTool(name) {
  const local = join(homedir(), '.elan', 'bin', process.platform === 'win32' ? `${name}.exe` : name);
  for (const cmd of [name, local]) {
    const r = spawnSync(cmd, ['--version'], { encoding: 'utf8' });
    if (r.status === 0) return { cmd, version: r.stdout.trim().split('\n')[0], onPath: cmd === name };
  }
  return null;
}

function elanInstallHelp() {
  return process.platform === 'win32'
    ? `Install Lean with elan (PowerShell):
  curl -O --location https://raw.githubusercontent.com/leanprover/elan/master/elan-init.ps1
  powershell -ExecutionPolicy Bypass -f elan-init.ps1
  del elan-init.ps1`
    : `Install Lean with elan:
  curl https://raw.githubusercontent.com/leanprover/elan/master/elan-init.sh -sSf | sh`;
}

function lakeHint() {
  const lake = findTool('lake');
  if (!lake) return `\nLean isn't installed yet, so lake build won't run.\n${elanInstallHelp()}\nThen open a new terminal so the updated PATH applies, and run lake build.`;
  if (!lake.onPath) return `\nLean is installed at ${dirname(lake.cmd)} but isn't on this terminal's PATH. Open a new terminal, then run lake build.`;
  return '';
}

async function main() {
  const argv = process.argv.slice(2);
  if (Object.hasOwn(DELEGATED, argv[0])) {
    process.exitCode = await DELEGATED[argv[0]](argv.slice(1));
    return;
  }
  const { pos, flags } = parseArgs(argv);
  const cmd = pos[0];

  if (!cmd || cmd === 'help' || flags.help) {
    printHelp();
    return;
  }

  if (cmd === 'doctor') {
    const node = Number(process.versions.node.split('.')[0]);
    const rows = [['node', node >= 20 ? `v${process.versions.node}` : null], ...['elan', 'lean', 'lake'].map((t) => [t, findTool(t)?.version || null])];
    for (const [k, v] of rows) console.log(`  ${v ? 'ok     ' : 'missing'}  ${k.padEnd(5)} ${v || ''}`);
    console.log(`  starters pin ${REGISTRY.toolchain}; elan downloads it on the first lake build.`);
    const hint = lakeHint();
    if (hint || rows.some(([, v]) => !v)) { console.log(hint || `
${elanInstallHelp()}`); process.exitCode = 1; }
    return;
  }

  if (cmd === 'list') {
    let tools = REGISTRY.tools;
    if (flags.tier) tools = tools.filter((t) => t.tier === flags.tier);
    if (flags.category) tools = tools.filter((t) => t.category === flags.category);
    if (flags.json) {
      console.log(JSON.stringify({ apiVersion: REGISTRY.apiVersion, stats: REGISTRY.stats, tools }, null, 2));
      return;
    }
    console.log(
      `Lean Directory registry (${REGISTRY.stats.coreTools} core kernel-audited + ${REGISTRY.stats.ecosystemTools || 0} ecosystem indexed = ${REGISTRY.stats.totalTools} tools, ${REGISTRY.stats.totalTheorems} proven theorems, 0 sorry)\n`
    );
    for (const t of tools) {
      const badge =
        t.tier === 'core'
          ? `${String(t.verification.theoremCount).padStart(2)} theorems  sha256:${t.verification.sourceSha256.slice(0, 12)}`
          : `github ★${t.github?.stars ?? 0}  [${t.verification.status}]`;
      console.log(`  ${t.slug.padEnd(24)} ${String(t.version).padEnd(7)} [${t.tier.padEnd(9)}]  ${badge}`);
      console.log(`    ${t.summary}`);
    }
    return;
  }

  if (cmd === 'verify') {
    const slug = pos[1];
    const tool = REGISTRY.tools.find((t) => t.slug === slug);
    if (!tool) {
      console.error(`Unknown tool "${slug}". Available: ${REGISTRY.tools.map((t) => t.slug).join(', ')}`);
      process.exitCode = 1;
      return;
    }
    if (flags.json) {
      console.log(JSON.stringify({ slug: tool.slug, version: tool.version, verification: tool.verification }, null, 2));
      return;
    }
    const v = tool.verification;
    console.log(`Tool:       ${tool.packageName}@${tool.version} (${tool.tier})`);
    if (v.theoremCount === undefined) {
      // Ecosystem tools are indexed from GitHub, not built by us: no theorem counts to print.
      console.log(`Status:     ${v.status.toUpperCase()}, not kernel-checked by Lean Directory`);
      if (v.note) console.log(`Note:       ${v.note}`);
      if (tool.lean?.toolchain) console.log(`Toolchain:  ${tool.lean.toolchain}`);
      console.log(`Repo:       ${tool.repository.url}`);
      console.log(`Check it:   git clone ${tool.repository.url} && cd ${tool.repository.repo} && lake build`);
      return;
    }
    console.log(`Status:     ${v.status.toUpperCase()} (${v.toolchain})`);
    console.log(`Theorems:   ${v.theoremCount} proven, ${v.sorryCount} sorry, ${v.customAxiomCount} custom axioms`);
    console.log(`Axioms:     [${v.axioms.join(', ')}]`);
    console.log(`Source SHA: ${v.sourceSha256}`);
    console.log(`Reproduce:  ${v.reproduceCmd}`);
    return;
  }

  if (cmd === 'diff') {
    const slug = pos[1];
    const tool = REGISTRY.tools.find((t) => t.slug === slug);
    if (!tool) {
      console.error(`Unknown tool "${slug}". Available: ${REGISTRY.tools.map((t) => t.slug).join(', ')}`);
      process.exitCode = 1;
      return;
    }
    const diff = buildToolDiff(tool, flags.from, flags.to);
    if (!diff.ok) {
      console.error(diff.error);
      process.exitCode = 1;
      return;
    }
    if (flags.json) {
      console.log(JSON.stringify(diff, null, 2));
      return;
    }
    console.log(`${diff.packageName}: ${diff.from} -> ${diff.to} (breaking: ${diff.breaking})`);
    for (const rel of diff.releases) {
      console.log(`\n  v${rel.version} (${rel.date})`);
      for (const c of rel.changes) console.log(`    - ${c}`);
      console.log(`    Migration: ${rel.migration}`);
    }
    return;
  }

  if (cmd === 'init') {
    const template = pos[1] || 'full';
    const targetDir = resolve(process.cwd(), flags.dir || `leansvm-${template}`);
    const projectName = flags.name || `leansvm-${template}`;

    if (existsSync(targetDir) && !flags.force) {
      console.error(`Target directory already exists: ${targetDir} (pass --force to overwrite)`);
      process.exitCode = 1;
      return;
    }

    const bundle = await fetchOrLocalInit({ template, projectName, apiUrl: flags.api });
    for (const file of bundle.files) {
      const dest = join(targetDir, file.path);
      mkdirSync(dirname(dest), { recursive: true });
      writeFileSync(dest, file.content, 'utf8');
    }

    if (flags.json) {
      console.log(JSON.stringify({ ok: true, targetDir, template: bundle.template, files: bundle.files.map((f) => f.path), source: bundle.source }, null, 2));
      return;
    }

    console.log(`Created Lean Directory starter (${bundle.template}) in ${targetDir}`);
    console.log(`Registry digest: ${bundle.registrySha256.slice(0, 16)} (${bundle.source})`);
    console.log(`Files written:   ${bundle.files.map((f) => f.path).join(', ')}`);
    console.log(`\nNext:\n  cd ${targetDir}\n  lake build`);
    const hint = lakeHint();
    if (hint) console.log(hint);
    return;
  }

  console.error(`Unknown command "${cmd}". Run "lean-solana --help".`);
  process.exitCode = 1;
}

main().catch((err) => {
  console.error(err?.message || String(err));
  process.exitCode = 1;
});
