// Lean Directory Cloudflare Worker & shared API router
import { inspectLiveMint } from '../../../packages/mint-proof/src/index.mjs';
import {
  INVARIANTS,
  DEMO_BUGGY_DIFFS,
  checkMoneyInvariants,
  verifyTxPolicy,
  scanSourceForMoneyBugs,
  generateMcpConfig,
} from '../../../packages/agent-guard/src/index.mjs';
import {
  VAULT_SPECS,
  VAULT_MUTATIONS,
  THEOREM_COUNT as VAULT_THEOREM_COUNT,
  evaluateVaultConfig,
} from '../../../packages/vault-specs/src/index.mjs';
import { REGISTRY } from '../../../registry/index.mjs';
import { TOOL_SCHEMA } from '../../../registry/schema.mjs';
import { VALID_TEMPLATES, buildStarterProject, buildToolDiff } from '../../../registry/templates.mjs';

const JSON_HEADERS = {
  'content-type': 'application/json; charset=utf-8',
  'cache-control': 'no-store',
  'x-content-type-options': 'nosniff',
  'access-control-allow-origin': '*',
  'access-control-allow-methods': 'GET, POST, OPTIONS',
  'access-control-allow-headers': 'content-type',
};

function json(data, status = 200) {
  return new Response(JSON.stringify(data), { status, headers: JSON_HEADERS });
}

export function buildPackagesPayload({ theoremCounts } = {}) {
  const core = REGISTRY.tools.filter((t) => t.tier === 'core');
  const totalTheorems = theoremCounts
    ? Object.values(theoremCounts).reduce((a, b) => a + b, 0)
    : REGISTRY.stats.totalTheorems;

  return {
    totalTheorems,
    totalTools: REGISTRY.stats.totalTools,
    coreTools: REGISTRY.stats.coreTools,
    ecosystemTools: REGISTRY.stats.ecosystemTools,
    sorrys: 0,
    toolchain: REGISTRY.toolchain,
    packages: core.map((t) => ({
      name: t.packageName,
      slug: t.slug,
      theorems: t.verification.theoremCount,
      summary: t.summary,
      installCmd: t.install.cli,
      repoUrl: `${t.repository.url}/tree/main/${t.repository.path}`,
    })),
    roadmap: [
      {
        name: '@leansvm/pr-action',
        summary: 'GitHub Action that runs Lean 4 money-math proofs on every pull request in a Solana repository.',
        stage: 'Queued next',
      },
      {
        name: '@leansvm/votor-lean',
        summary: 'Alpenglow 150ms finality certificate verifier implementing SIMD-0326 and SIMD-0387 BLS stake checks.',
        stage: 'Spec phase',
      },
      {
        name: '@leansvm/tx-verify',
        summary: 'Formal Solana v0/v1 transaction byte parser proving an unsigned tx cannot silently drain SOL or grant delegates.',
        stage: 'Spec phase',
      },
      {
        name: '@leansvm/invariant-wallet',
        summary: 'Prompt-injection-proof spending policies compiled to Lean 4 for autonomous Solana agent wallets and x402 payments.',
        stage: 'Research',
      },
    ],
    vaultSpecs: VAULT_SPECS,
    vaultMutations: VAULT_MUTATIONS,
    guardDiffs: DEMO_BUGGY_DIFFS,
    mcpConfig: generateMcpConfig(),
  };
}

export async function handleApiRequest(request, env = {}, opts = {}) {
  const url = new URL(request.url);
  const path = url.pathname;

  if (request.method === 'OPTIONS') {
    return new Response(null, { status: 204, headers: JSON_HEADERS });
  }

  // =========================================================================
  // Permissionless Versioned Registry API (/v1/*)
  // =========================================================================
  if ((path === '/v1' || path === '/v1/' || path === '/v1/index') && request.method === 'GET') {
    return json({
      ok: true,
      apiVersion: REGISTRY.apiVersion,
      name: REGISTRY.name,
      origin: REGISTRY.origin,
      tagline: REGISTRY.tagline,
      altTagline: REGISTRY.altTagline,
      toolchain: REGISTRY.toolchain,
      registrySha256: REGISTRY.registrySha256,
      generatedAt: REGISTRY.generatedAt,
      stats: REGISTRY.stats,
      endpoints: REGISTRY.endpoints,
      templates: VALID_TEMPLATES,
    });
  }

  if (path === '/v1/schema' && request.method === 'GET') {
    return json(TOOL_SCHEMA);
  }

  if (path === '/v1/tools' && request.method === 'GET') {
    const tier = url.searchParams.get('tier');
    const category = url.searchParams.get('category');
    const q = (url.searchParams.get('q') || '').trim().toLowerCase();
    let tools = REGISTRY.tools;
    if (tier) tools = tools.filter((t) => t.tier === tier);
    if (category) tools = tools.filter((t) => t.category === category);
    if (q) {
      tools = tools.filter(
        (t) =>
          t.slug.toLowerCase().includes(q) ||
          t.packageName.toLowerCase().includes(q) ||
          t.summary.toLowerCase().includes(q)
      );
    }
    return json({
      ok: true,
      apiVersion: REGISTRY.apiVersion,
      registrySha256: REGISTRY.registrySha256,
      count: tools.length,
      tools,
    });
  }

  if (path === '/v1/init' && request.method === 'GET') {
    const template = (url.searchParams.get('template') || 'full').trim();
    const projectName = (url.searchParams.get('name') || `leansvm-${template}`).trim();
    const result = buildStarterProject({ template, projectName });
    return json(result, result.ok ? 200 : 400);
  }

  const toolVerifyMatch = path.match(/^\/v1\/tools\/([a-z0-9-]+)\/verify$/);
  if (toolVerifyMatch && request.method === 'GET') {
    const slug = toolVerifyMatch[1];
    const tool = REGISTRY.tools.find((t) => t.slug === slug);
    if (!tool) return json({ ok: false, error: `Tool "${slug}" not found.` }, 404);
    return json({
      ok: true,
      slug: tool.slug,
      packageName: tool.packageName,
      version: tool.version,
      tier: tool.tier,
      verification: tool.verification,
    });
  }

  const toolDetailMatch = path.match(/^\/v1\/tools\/([a-z0-9-]+)$/);
  if (toolDetailMatch && request.method === 'GET') {
    const slug = toolDetailMatch[1];
    const tool = REGISTRY.tools.find((t) => t.slug === slug);
    if (!tool) return json({ ok: false, error: `Tool "${slug}" not found.` }, 404);
    return json({ ok: true, apiVersion: REGISTRY.apiVersion, tool });
  }

  const toolDiffMatch = path.match(/^\/v1\/diff\/([a-z0-9-]+)$/);
  if (toolDiffMatch && request.method === 'GET') {
    const slug = toolDiffMatch[1];
    const tool = REGISTRY.tools.find((t) => t.slug === slug);
    if (!tool) return json({ ok: false, error: `Tool "${slug}" not found.` }, 404);
    const fromVer = url.searchParams.get('from') || undefined;
    const toVer = url.searchParams.get('to') || undefined;
    const diff = buildToolDiff(tool, fromVer, toVer);
    return json(diff, diff.ok ? 200 : 400);
  }

  if (path === '/api/health' && request.method === 'GET') {
    const payload = buildPackagesPayload({ theoremCounts: opts.theoremCounts });
    return json({
      ok: true,
      packages: payload.packages.length,
      theorems: payload.totalTheorems,
      sorrys: 0,
      toolchain: payload.toolchain,
    });
  }

  if (path === '/api/packages' && request.method === 'GET') {
    return json(buildPackagesPayload({ theoremCounts: opts.theoremCounts }));
  }

  if (path === '/api/inspect' && request.method === 'GET') {
    const mint = (url.searchParams.get('mint') || '').trim();
    if (!mint || mint.length < 32 || mint.length > 48) {
      return json({ ok: false, error: 'Provide a valid base58 Solana mint address (32–48 chars).' }, 400);
    }
    const rpcUrl = env.SOLANA_RPC_URL || 'https://api.mainnet-beta.solana.com';
    try {
      const result = await inspectLiveMint(mint, { rpcUrl, fetchImpl: opts.fetchImpl || fetch });
      return json(result, result.ok ? 200 : 400);
    } catch (err) {
      return json({ ok: false, error: err?.message || 'RPC inspection failed' }, 502);
    }
  }

  if (path === '/api/vault-check' && request.method === 'POST') {
    let body = {};
    try {
      body = await request.json();
    } catch {
      return json({ ok: false, error: 'Invalid JSON body' }, 400);
    }
    const mutations = Array.isArray(body.mutations) ? body.mutations.map(String) : [];
    const result = evaluateVaultConfig(mutations);
    return json({ ok: true, ...result });
  }

  if (path === '/api/guard-check' && request.method === 'POST') {
    let body = {};
    try {
      body = await request.json();
    } catch {
      return json({ ok: false, error: 'Invalid JSON body' }, 400);
    }
    const result = checkMoneyInvariants(body);
    return json(result);
  }

  if (path === '/api/guard-scan' && request.method === 'POST') {
    let body = {};
    try {
      body = await request.json();
    } catch {
      return json({ ok: false, error: 'Invalid JSON body' }, 400);
    }
    if (typeof body.source !== 'string') {
      return json({ ok: false, error: 'Provide { source: string, filename?: string }' }, 400);
    }
    const result = scanSourceForMoneyBugs(body.source, typeof body.filename === 'string' ? body.filename : 'input.ts');
    return json(result);
  }

  if (path === '/api/tx-policy' && request.method === 'POST') {
    let body = {};
    try {
      body = await request.json();
    } catch {
      return json({ ok: false, error: 'Invalid JSON body' }, 400);
    }
    const result = verifyTxPolicy(body);
    return json(result);
  }

  return json({ ok: false, error: 'Not found' }, 404);
}

export default {
  async fetch(request, env) {
    const url = new URL(request.url);
    if (url.pathname.startsWith('/api/') || url.pathname === '/v1' || url.pathname.startsWith('/v1/')) {
      return handleApiRequest(request, env);
    }
    if (env.ASSETS) {
      return env.ASSETS.fetch(request);
    }
    return new Response('Not found', { status: 404 });
  },
};
