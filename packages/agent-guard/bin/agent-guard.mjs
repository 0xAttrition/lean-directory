#!/usr/bin/env node
import fs from "node:fs";
import os from "node:os";
import path from "node:path";
import { spawnSync } from "node:child_process";
import {
  PACKAGE_META,
  INVARIANTS,
  DEMO_BUGGY_DIFFS,
  checkMoneyInvariants,
  checkSlippageGuard,
  verifyTxPolicy,
  scanSourceForMoneyBugs,
  inspectAiDiff,
  generatePreCommitHook,
  generateMcpConfig,
  evaluateTxFirewall,
  FIREWALL_DEFAULT_POLICY,
} from "../src/index.mjs";

const MCP_PROTOCOL_VERSION = "2024-11-05";

/**
 * Strip Lean line (`-- ...`) and nested block (`/- ... -/`) comments before scanning for `sorry` / `axiom`.
 */
function stripLeanComments(source) {
  let out = "";
  let i = 0;
  let blockDepth = 0;
  let inString = false;

  while (i < source.length) {
    const ch = source[i];
    const next = source[i + 1];

    if (blockDepth > 0) {
      if (ch === "/" && next === "-") {
        blockDepth++;
        i += 2;
      } else if (ch === "-" && next === "/") {
        blockDepth--;
        i += 2;
      } else {
        if (ch === "\n") out += "\n";
        i++;
      }
      continue;
    }

    if (inString) {
      out += ch;
      if (ch === "\\" && i + 1 < source.length) {
        out += source[i + 1];
        i += 2;
        continue;
      }
      if (ch === '"') inString = false;
      i++;
      continue;
    }

    if (ch === '"') {
      inString = true;
      out += ch;
      i++;
      continue;
    }

    if (ch === "/" && next === "-") {
      blockDepth = 1;
      i += 2;
      continue;
    }

    if (ch === "-" && next === "-") {
      while (i < source.length && source[i] !== "\n") i++;
      continue;
    }

    out += ch;
    i++;
  }

  return out;
}

/**
 * Scan a list of `.lean` files for forbidden `sorry` placeholders or custom `axiom` declarations.
 */
export function scanLeanFiles(filePaths) {
  const violations = [];
  for (const filePath of filePaths) {
    const raw = fs.readFileSync(filePath, "utf8");
    const stripped = stripLeanComments(raw);
    const lines = stripped.split(/\r?\n/);

    for (let idx = 0; idx < lines.length; idx++) {
      const line = lines[idx];
      // sorry and its equivalents: admit, native_decide (trusts the compiler), skipping the kernel check.
      const hole = line.match(/\b(sorry|admit|native_decide|debug\.skipKernelTC)\b/);
      if (hole) {
        violations.push({
          file: filePath,
          line: idx + 1,
          rule: "no-sorry",
          message: `Forbidden \`${hole[1]}\` found.`,
        });
      }
      if (/^\s*(?:private\s+|protected\s+)?axiom\b/.test(line)) {
        violations.push({
          file: filePath,
          line: idx + 1,
          rule: "no-custom-axiom",
          message: "Forbidden custom `axiom` declaration found.",
        });
      }
    }
  }
  return violations;
}

function collectLeanFiles(rootDir) {
  const results = [];
  const skipDirs = new Set([".lake", "node_modules", ".git", "dist", "build"]);

  function walk(dir) {
    let entries;
    try {
      entries = fs.readdirSync(dir, { withFileTypes: true });
    } catch {
      return;
    }
    for (const entry of entries) {
      if (skipDirs.has(entry.name)) continue;
      const fullPath = path.join(dir, entry.name);
      if (entry.isDirectory()) {
        walk(fullPath);
      } else if (entry.isFile() && entry.name.endsWith(".lean")) {
        results.push(fullPath);
      }
    }
  }

  walk(rootDir);
  return results.sort();
}

function resolveEnvWithElan() {
  const env = { ...process.env };
  const elanBin = path.join(os.homedir(), ".elan", "bin");
  if (fs.existsSync(elanBin)) {
    const sep = process.platform === "win32" ? ";" : ":";
    const pathKey = Object.keys(env).find((k) => k.toLowerCase() === "path") ?? "PATH";
    const current = env[pathKey] ?? "";
    if (!current.toLowerCase().includes(elanBin.toLowerCase())) {
      env[pathKey] = `${elanBin}${sep}${current}`;
    }
  }
  return env;
}

function parseFlags(args) {
  const flags = { _: [] };
  for (let i = 0; i < args.length; i++) {
    const token = args[i];
    if (token.startsWith("--")) {
      const eqIdx = token.indexOf("=");
      if (eqIdx !== -1) {
        flags[token.slice(2, eqIdx)] = token.slice(eqIdx + 1);
      } else {
        const key = token.slice(2);
        const next = args[i + 1];
        if (next && !next.startsWith("--")) {
          flags[key] = next;
          i++;
        } else {
          flags[key] = true;
        }
      }
    } else {
      flags._.push(token);
    }
  }
  return flags;
}

function cmdInit(args) {
  const flags = parseFlags(args);
  const targetDir = path.resolve(typeof flags.dir === "string" ? flags.dir : process.cwd());
  fs.mkdirSync(targetDir, { recursive: true });

  const configPath = path.join(targetDir, ".leansvm-guard.json");
  const config = {
    schemaVersion: 1,
    package: PACKAGE_META.name,
    leanToolchain: PACKAGE_META.leanToolchain,
    forbidSorry: true,
    forbidCustomAxiom: true,
    invariantsCount: INVARIANTS.length,
    mcp: generateMcpConfig(),
  };

  fs.writeFileSync(configPath, JSON.stringify(config, null, 2) + "\n", "utf8");

  const hookScript = generatePreCommitHook();
  let hookWrittenPath = null;
  if (flags["write-hook"]) {
    const gitHooksDir = path.join(targetDir, ".git", "hooks");
    fs.mkdirSync(gitHooksDir, { recursive: true });
    hookWrittenPath = path.join(gitHooksDir, "pre-commit");
    fs.writeFileSync(hookWrittenPath, hookScript, { encoding: "utf8", mode: 0o755 });
  }

  if (flags.json) {
    process.stdout.write(
      JSON.stringify(
        {
          ok: true,
          configPath,
          hookWrittenPath,
          preCommitHook: hookScript,
          mcpConfig: config.mcp,
        },
        null,
        2
      ) + "\n"
    );
    return 0;
  }

  process.stdout.write(`Wrote ${configPath}\n`);
  if (hookWrittenPath) {
    process.stdout.write(`Wrote executable pre-commit hook to ${hookWrittenPath}\n`);
  } else {
    process.stdout.write(
      [
        "",
        "Pre-commit hook setup (.git/hooks/pre-commit):",
        "---------------------------------------------",
        hookScript.trimEnd(),
        "",
        "Run `leansvm-guard init --write-hook` to install the hook automatically.",
        "",
        "MCP setup (Claude Code / Codex / Cursor):",
        JSON.stringify(config.mcp, null, 2),
        "",
      ].join("\n")
    );
  }
  return 0;
}

function cmdCheck(args) {
  const flags = parseFlags(args);
  const targetDir = path.resolve(typeof flags.dir === "string" ? flags.dir : process.cwd());

  let leanFiles;
  if (typeof flags.files === "string" && flags.files.trim().length > 0) {
    leanFiles = flags.files
      .split(",")
      .map((f) => path.resolve(targetDir, f.trim()))
      .filter((f) => fs.existsSync(f));
  } else {
    leanFiles = collectLeanFiles(targetDir);
  }

  const violations = scanLeanFiles(leanFiles);

  let lakeResult = { skipped: true, ok: true, status: 0, output: "" };
  const hasLakefile =
    fs.existsSync(path.join(targetDir, "lakefile.toml")) ||
    fs.existsSync(path.join(targetDir, "lakefile.lean"));

  if (!flags["no-lake"] && hasLakefile) {
    const env = resolveEnvWithElan();
    const res = spawnSync("lake", ["build"], {
      cwd: targetDir,
      env,
      encoding: "utf8",
      shell: false,
    });
    const ok = !res.error && res.status === 0;
    const output = [res.stdout, res.stderr, res.error?.message].filter(Boolean).join("\n").trim();
    lakeResult = { skipped: false, ok, status: res.status ?? 1, output };
  }

  const ok = violations.length === 0 && lakeResult.ok;

  if (flags.json) {
    process.stdout.write(
      JSON.stringify(
        {
          ok,
          targetDir,
          scannedFiles: leanFiles,
          violations,
          lakeBuild: lakeResult,
        },
        null,
        2
      ) + "\n"
    );
    return ok ? 0 : 1;
  }

  process.stdout.write(`Scanned ${leanFiles.length} .lean file(s) in ${targetDir}\n`);
  if (violations.length > 0) {
    for (const v of violations) {
      process.stderr.write(`FAIL [${v.rule}] ${v.file}:${v.line} - ${v.message}\n`);
    }
  } else {
    process.stdout.write("PASS zero `sorry`, zero custom `axiom`.\n");
  }

  if (!lakeResult.skipped) {
    if (lakeResult.ok) {
      process.stdout.write("PASS `lake build` exited 0.\n");
    } else {
      process.stderr.write(`FAIL \`lake build\` exited ${lakeResult.status}:\n${lakeResult.output}\n`);
    }
  } else if (!flags["no-lake"]) {
    process.stdout.write("SKIP `lake build` (no lakefile.toml or lakefile.lean in target directory).\n");
  }

  return ok ? 0 : 1;
}

const SCANNABLE_EXTENSIONS = new Set([".js", ".mjs", ".cjs", ".ts", ".tsx", ".jsx", ".lean"]);

function collectScannableFiles(targetPath) {
  const stat = fs.statSync(targetPath);
  if (stat.isFile()) {
    return [targetPath];
  }

  const results = [];
  const skipDirs = new Set([".lake", "node_modules", ".git", "dist", "build", "coverage"]);

  function walk(dir) {
    let entries;
    try {
      entries = fs.readdirSync(dir, { withFileTypes: true });
    } catch {
      return;
    }
    for (const entry of entries) {
      if (skipDirs.has(entry.name)) continue;
      const fullPath = path.join(dir, entry.name);
      if (entry.isDirectory()) {
        walk(fullPath);
      } else if (entry.isFile() && SCANNABLE_EXTENSIONS.has(path.extname(entry.name).toLowerCase())) {
        results.push(fullPath);
      }
    }
  }

  walk(targetPath);
  return results.sort();
}

function cmdScan(args) {
  const flags = parseFlags(args);
  const rawTarget = flags._[0] ?? (typeof flags.dir === "string" ? flags.dir : process.cwd());
  const targetPath = path.resolve(rawTarget);

  if (!fs.existsSync(targetPath)) {
    const errMsg = `Target path does not exist: ${targetPath}`;
    if (flags.json) {
      process.stdout.write(
        JSON.stringify({ ok: false, error: errMsg, targetPath, scannedFiles: [], findingCount: 0, findings: [] }, null, 2) +
          "\n"
      );
    } else {
      process.stderr.write(`FAIL ${errMsg}\n`);
    }
    return 1;
  }

  const files = collectScannableFiles(targetPath);
  const findings = [];

  for (const filePath of files) {
    const src = fs.readFileSync(filePath, "utf8");
    const res = scanSourceForMoneyBugs(src, filePath);
    for (const f of res.findings) {
      findings.push({
        file: filePath,
        ...f,
      });
    }
  }

  const ok = findings.length === 0;

  if (flags.json) {
    process.stdout.write(
      JSON.stringify(
        {
          ok,
          targetPath,
          scannedFiles: files,
          findingCount: findings.length,
          findings,
        },
        null,
        2
      ) + "\n"
    );
    return ok ? 0 : 1;
  }

  process.stdout.write(`Scanned ${files.length} file(s) in ${targetPath}\n`);
  if (ok) {
    process.stdout.write("PASS 0 money-math or Lean proof violations found.\n");
    return 0;
  }

  for (const f of findings) {
    process.stderr.write(
      `FAIL [${String(f.severity).toUpperCase()}] ${f.file}:${f.line} (${f.rule} -> ${f.theorem})\n` +
        `  code: ${f.snippet}\n` +
        `  fix:  ${f.fix}\n`
    );
  }
  process.stderr.write(`Found ${findings.length} violation(s).\n`);
  return 1;
}

const MCP_TOOLS = [
  {
    name: "verify_money_math",
    description:
      "Deterministically verify Solana AI-agent lamport split conservation, basis-point fee bounds, SOL gas reserve floor, dual-source slippage, and monotonic lease lock using BigInt math backed by Lean 4 theorems.",
    inputSchema: {
      type: "object",
      properties: {
        poolLamports: { type: ["integer", "string"], description: "Distributable lamport pool." },
        weights: {
          type: "array",
          items: { type: ["integer", "string"] },
          description: "Recipient weights (positive total).",
        },
        reserveLamports: { type: ["integer", "string"], description: "Minimum SOL gas reserve in lamports." },
        walletBalanceLamports: { type: ["integer", "string"], description: "Current wallet lamport balance." },
        feeBps: { type: ["integer", "string"], description: "Fee in basis points (0..10000)." },
        quotedPrice: { type: ["integer", "string"], description: "Quoted execution price (scaled integer)." },
        poolPrice: { type: ["integer", "string"], description: "Reference pool price (scaled integer > 0)." },
        maxSlippageBps: { type: ["integer", "string"], description: "Maximum allowed slippage in bps." },
        nowSec: { type: ["integer", "string"], description: "Current unix timestamp in seconds." },
        leaseUntilSec: { type: ["integer", "string"], description: "Existing lease expiry unix timestamp." },
        leaseDurationSec: { type: ["integer", "string"], description: "New lease duration in seconds (default 60)." },
        settledNonces: {
          type: "array",
          items: { type: ["integer", "string"] },
          description: "Optional list of already-settled intent nonces.",
        },
        intentNonce: { type: ["integer", "string"], description: "Optional candidate intent nonce." },
      },
      required: [
        "poolLamports",
        "weights",
        "reserveLamports",
        "walletBalanceLamports",
        "feeBps",
        "quotedPrice",
        "poolPrice",
        "maxSlippageBps",
        "nowSec",
        "leaseUntilSec",
      ],
    },
  },
  {
    name: "check_slippage_guard",
    description:
      "Evaluate the proven integer basis-point dual-source slippage check (|quotedPrice - poolPrice| * 10000 <= poolPrice * maxSlippageBps).",
    inputSchema: {
      type: "object",
      properties: {
        quotedPrice: { type: ["integer", "string"] },
        poolPrice: { type: ["integer", "string"] },
        maxSlippageBps: { type: ["integer", "string"] },
      },
      required: ["quotedPrice", "poolPrice", "maxSlippageBps"],
    },
  },
  {
    name: "list_invariants",
    description:
      "List all formally proven Lean 4 theorems in the @leansvm/agent-guard AgentGuard library.",
    inputSchema: {
      type: "object",
      properties: {
        category: {
          type: "string",
          enum: ["money-math", "slippage", "lease", "transaction", "reconciliation", "wire-format", "firewall"],
          description: "Optional invariant category filter.",
        },
      },
    },
  },
  {
    name: "inspect_ai_diff",
    description:
      "Inspect a Solana AI-agent code snippet or demo buggy PR diff for lamport overpay, bps > 10000 overflow, reserve drain, or Lean sorry/axiom violations.",
    inputSchema: {
      type: "object",
      properties: {
        diffId: {
          type: "string",
          description: "Optional demo diff id (float-lamport-overpay, unchecked-bps-overflow, gas-reserve-drain).",
        },
        code: {
          type: "string",
          description: "Optional JS/TS/Rust/Lean source or diff text to scan.",
        },
      },
    },
  },
  {
    name: "scan_code_for_money_bugs",
    description:
      "Statically scan JS/TS or Lean 4 source code for floating-point lamport arithmetic, unchecked bps > 10000 calculations, unsafe Number() casts on u64 lamports, missing SOL gas reserve checks, and Lean sorry/axiom violations.",
    inputSchema: {
      type: "object",
      properties: {
        code: {
          type: "string",
          description: "JS/TS or Lean 4 source code to scan.",
        },
        filename: {
          type: "string",
          description: "Optional filename (e.g. payout.mjs, Vault.lean) to select language rules.",
        },
      },
      required: ["code"],
    },
  },
  {
    name: "verify_tx_policy",
    description:
      "Verify pre-sign Solana agent transaction guardrails matching AgentGuard.Transaction: rent-exempt payout floor (>= 890880 lamports), single-tx cap, program allowlist membership, and locked withdrawal destination.",
    inputSchema: {
      type: "object",
      properties: {
        amountLamports: { type: ["integer", "string"], description: "Outbound lamport amount." },
        maxTxLamports: { type: ["integer", "string"], description: "Maximum permitted single-transaction lamports." },
        rentFloorLamports: {
          type: ["integer", "string"],
          description: "Configured rent floor in lamports (must be >= 890880; defaults to 890880).",
        },
        programId: { type: "string", description: "Target Solana program ID to invoke." },
        allowedPrograms: {
          type: "array",
          items: { type: "string" },
          description: "Allowlisted Solana program IDs.",
        },
        dest: { type: "string", description: "Destination pubkey for withdrawal." },
        withdrawTo: { type: "string", description: "Locked policy withdrawal destination pubkey." },
      },
      required: ["amountLamports", "maxTxLamports", "programId", "allowedPrograms", "dest", "withdrawTo"],
    },
  },
  {
    name: "check_transaction_firewall",
    description:
      "Decode a serialized legacy or v0 Solana transaction (base64, base58 or hex, max 2048 bytes) and check its top-level instructions against a pre-sign policy backed by AgentGuard.Firewall: durable nonce plus an authority operation or upgrade always blocks, unknown or malformed instructions on System/Stake/Loader/Token/Token-2022/ComputeBudget always block, lamport outflow from tracked accounts (transfers, account creation, payer rent, withdrawals, splits, merges, native-token transfers, closes and sweeps) is capped, debits whose amount depends on on-chain state block unless debitBounds supplies a bound, the signer keeps the rent floor, and by default only those six programs are allowed and authority changes, authority initialisation, closes, approvals and burns block. JS-only checks, tested but not proved in Lean: token Transfer/TransferChecked/Approve/Burn from a protected account are capped per mint in token base units (policy.tokenOutflowCaps; an unlisted mint, or plain Transfer/Approve which name no mint, blocks), the fee (base plus priority) is capped by policy.maxFeeLamports (default 0.01 SOL), and Allocate/Assign on a protected account blocks. With no signer given every signer of the message is protected. Trust limits: top-level instructions only, CPI inner instructions are not inspected; lookup table contents, debit bounds and signer balance are taken from the caller. Best verdict is no_top_level_violation, never safe. Runs locally with no RPC.",
    inputSchema: {
      type: "object",
      properties: {
        transaction: { type: "string", description: "Serialized transaction (signed or with zeroed signatures)." },
        encoding: { type: "string", enum: ["base64", "base58", "hex"], description: "Default base64." },
        signer: { type: "string", description: "Signer whose funds are protected. Omitted: every signer of the message is protected." },
        signerBalanceLamports: { type: ["string", "integer"], description: "Signer balance; required for the rent-floor check when the signer pays lamports." },
        trackedAccounts: { type: "array", items: { type: "string" }, description: "Extra accounts whose debits count toward the cap (nonce, stake or token accounts, multisig authorities). Max 16." },
        debitBounds: {
          type: "object",
          additionalProperties: { type: ["string", "integer"] },
          description: "Instruction index -> upper bound in lamports for a debit whose amount depends on on-chain state (closes, sweeps, merges, payer rent). The response lists which instructions need one under needsDebitBounds. Max 64.",
        },
        addressLookupTables: {
          type: "object",
          additionalProperties: { type: "array", items: { type: "string" } },
          description: "Lookup table address -> its full ordered address list. Max 16 tables x 256 addresses.",
        },
        policy: {
          type: "object",
          description: `Policy overrides. Defaults: ${JSON.stringify(FIREWALL_DEFAULT_POLICY)}. Unknown keys are rejected.`,
        },
      },
      required: ["transaction"],
    },
  },
];

function handleToolCall(name, args = {}) {
  switch (name) {
    case "verify_money_math": {
      const result = checkMoneyInvariants(args);
      return {
        content: [{ type: "text", text: JSON.stringify(result, null, 2) }],
        structuredContent: result,
        isError: false,
      };
    }
    case "check_slippage_guard": {
      const result = checkSlippageGuard(args);
      return {
        content: [{ type: "text", text: JSON.stringify(result, null, 2) }],
        structuredContent: result,
        isError: false,
      };
    }
    case "list_invariants": {
      const filtered = args?.category
        ? INVARIANTS.filter((inv) => inv.category === args.category)
        : INVARIANTS;
      const result = {
        package: PACKAGE_META,
        count: filtered.length,
        invariants: filtered,
      };
      return {
        content: [{ type: "text", text: JSON.stringify(result, null, 2) }],
        structuredContent: result,
        isError: false,
      };
    }
    case "inspect_ai_diff": {
      const result =
        !args?.diffId && !args?.code
          ? {
              ok: true,
              mode: "catalog",
              count: DEMO_BUGGY_DIFFS.length,
              diffs: DEMO_BUGGY_DIFFS,
            }
          : inspectAiDiff(args);
      return {
        content: [{ type: "text", text: JSON.stringify(result, null, 2) }],
        structuredContent: result,
        isError: false,
      };
    }
    case "scan_code_for_money_bugs": {
      const result = scanSourceForMoneyBugs(args?.code ?? "", args?.filename ?? "");
      return {
        content: [{ type: "text", text: JSON.stringify(result, null, 2) }],
        structuredContent: result,
        isError: false,
      };
    }
    case "verify_tx_policy": {
      const result = verifyTxPolicy(args);
      return {
        content: [{ type: "text", text: JSON.stringify(result, null, 2) }],
        structuredContent: result,
        isError: false,
      };
    }
    case "check_transaction_firewall": {
      const result = evaluateTxFirewall(args);
      return {
        content: [{ type: "text", text: JSON.stringify(result, null, 2) }],
        structuredContent: result,
        isError: result.inputError === true,
      };
    }
    default:
      return {
        content: [{ type: "text", text: `Unknown tool: ${name}` }],
        isError: true,
      };
  }
}

function handleJsonRpcMessage(msg) {
  if (!msg || typeof msg !== "object" || msg.jsonrpc !== "2.0") {
    return {
      jsonrpc: "2.0",
      id: msg?.id ?? null,
      error: { code: -32600, message: "Invalid Request" },
    };
  }

  const { id, method, params } = msg;

  // Notifications have no `id` and expect no reply.
  if (id === undefined) {
    return null;
  }

  switch (method) {
    case "initialize":
      return {
        jsonrpc: "2.0",
        id,
        result: {
          protocolVersion: MCP_PROTOCOL_VERSION,
          capabilities: {
            tools: { listChanged: false },
          },
          serverInfo: {
            name: PACKAGE_META.name,
            version: PACKAGE_META.version,
          },
        },
      };
    case "ping":
      return { jsonrpc: "2.0", id, result: {} };
    case "tools/list":
      return {
        jsonrpc: "2.0",
        id,
        result: {
          tools: MCP_TOOLS,
        },
      };
    case "tools/call": {
      const toolName = params?.name;
      const toolArgs = params?.arguments ?? {};
      if (typeof toolName !== "string") {
        return {
          jsonrpc: "2.0",
          id,
          error: { code: -32602, message: "Missing params.name for tools/call" },
        };
      }
      return {
        jsonrpc: "2.0",
        id,
        result: handleToolCall(toolName, toolArgs),
      };
    }
    default:
      return {
        jsonrpc: "2.0",
        id,
        error: { code: -32601, message: `Method not found: ${String(method)}` },
      };
  }
}

function cmdMcp() {
  let buffer = Buffer.alloc(0);
  let useContentLength = false;

  function send(response) {
    if (!response) return;
    const payload = JSON.stringify(response);
    if (useContentLength) {
      const bytes = Buffer.byteLength(payload, "utf8");
      process.stdout.write(`Content-Length: ${bytes}\r\n\r\n${payload}`);
    } else {
      process.stdout.write(payload + "\n");
    }
  }

  function processPayload(rawText) {
    const trimmed = rawText.trim();
    if (!trimmed) return;
    let parsed;
    try {
      parsed = JSON.parse(trimmed);
    } catch {
      send({
        jsonrpc: "2.0",
        id: null,
        error: { code: -32700, message: "Parse error" },
      });
      return;
    }

    if (Array.isArray(parsed)) {
      const responses = parsed.map(handleJsonRpcMessage).filter(Boolean);
      if (responses.length > 0) send(responses);
    } else {
      send(handleJsonRpcMessage(parsed));
    }
  }

  function drainBuffer() {
    while (buffer.length > 0) {
      // Skip leading blank lines between frames
      while (buffer.length > 0 && (buffer[0] === 0x0d || buffer[0] === 0x0a)) {
        buffer = buffer.subarray(1);
      }
      if (buffer.length === 0) return;

      const preview = buffer.subarray(0, 64).toString("utf8");
      if (/^(?:Content-Length|Content-Type):/i.test(preview)) {
        useContentLength = true;
        let sepLen = 4;
        let headerEnd = buffer.indexOf("\r\n\r\n");
        if (headerEnd === -1) {
          headerEnd = buffer.indexOf("\n\n");
          sepLen = 2;
        }
        if (headerEnd === -1) return;
        const headerText = buffer.subarray(0, headerEnd).toString("utf8");
        const match = /Content-Length:\s*(\d+)/i.exec(headerText);
        if (!match) {
          buffer = buffer.subarray(headerEnd + sepLen);
          continue;
        }
        const contentLen = Number.parseInt(match[1], 10);
        const bodyStart = headerEnd + sepLen;
        if (buffer.length < bodyStart + contentLen) return;
        const body = buffer.subarray(bodyStart, bodyStart + contentLen).toString("utf8");
        buffer = buffer.subarray(bodyStart + contentLen);
        processPayload(body);
      } else {
        const nlIdx = buffer.indexOf("\n");
        if (nlIdx === -1) return;
        const line = buffer.subarray(0, nlIdx).toString("utf8");
        buffer = buffer.subarray(nlIdx + 1);
        processPayload(line);
      }
    }
  }

  process.stdin.on("data", (chunk) => {
    buffer = Buffer.concat([buffer, Buffer.isBuffer(chunk) ? chunk : Buffer.from(chunk, "utf8")]);
    drainBuffer();
  });

  process.stdin.on("end", () => {
    if (buffer.length > 0) {
      const leftover = buffer.toString("utf8").trim();
      buffer = Buffer.alloc(0);
      if (leftover && !/^(?:Content-Length|Content-Type):/i.test(leftover)) {
        processPayload(leftover);
      }
    }
  });
}

const FIREWALL_VALUE_FLAGS = ["request", "encoding", "signer", "balance", "track", "alts", "max-outflow", "min-rent", "allow"];

export function cmdFirewall(args) {
  // --json is boolean: strip it first so parseFlags cannot take the next token as its value.
  const flags = parseFlags(args.filter((a) => a !== "--json"));
  if (args.includes("--json")) flags.json = true;
  // A misspelled policy flag must not silently fall back to the default policy.
  for (const [key, value] of Object.entries(flags)) {
    if (key === "_") continue;
    const err = key === "json"
      ? (value === true ? null : `--json takes no value`)
      : !FIREWALL_VALUE_FLAGS.includes(key) ? `unknown option --${key}`
      : typeof value !== "string" ? `--${key} needs a value` : null;
    if (err) {
      process.stderr.write(`FAIL ${err}\n`);
      return 1;
    }
  }
  if (flags._.length > 1) {
    process.stderr.write(`FAIL unexpected argument ${flags._[1]}\n`);
    return 1;
  }
  let request;
  try {
    request = typeof flags.request === "string" ? JSON.parse(fs.readFileSync(flags.request, "utf8")) : {};
    if (flags._[0]) request.transaction = flags._[0];
    if (typeof flags.encoding === "string") request.encoding = flags.encoding;
    if (typeof flags.signer === "string") request.signer = flags.signer;
    if (typeof flags.balance === "string") request.signerBalanceLamports = flags.balance;
    if (typeof flags.track === "string") request.trackedAccounts = flags.track.split(",");
    if (typeof flags.alts === "string") request.addressLookupTables = JSON.parse(fs.readFileSync(flags.alts, "utf8"));
    const policy = { ...(request.policy ?? {}) };
    if (typeof flags["max-outflow"] === "string") policy.maxTotalOutflowLamports = flags["max-outflow"];
    if (typeof flags["min-rent"] === "string") policy.minRentFloorLamports = flags["min-rent"];
    // Replaces the default allowlist (the six decoded programs).
    if (typeof flags.allow === "string") policy.allowedPrograms = flags.allow.split(",");
    request.policy = policy;
  } catch (err) {
    process.stderr.write(`FAIL could not read firewall request: ${err.message}\n`);
    return 1;
  }

  const result = evaluateTxFirewall(request);
  if (flags.json) {
    process.stdout.write(JSON.stringify(result, null, 2) + "\n");
    return result.ok ? 0 : 1;
  }
  if (result.inputError) {
    for (const e of result.errors) process.stderr.write(`FAIL ${e}\n`);
    return 1;
  }
  process.stdout.write(`${result.version} transaction, ${result.instructions.length} top-level instruction(s), signer ${result.signer}\n`);
  for (const ix of result.instructions) {
    const amount = ix.lamportsOut ?? "an unknown amount (pass debitBounds)";
    const out = ix.lamportsOut !== "0" ? ` debits ${amount} from ${ix.sourceAccount ?? "unresolved account"}` : "";
    process.stdout.write(`  #${ix.index} ${ix.kind} (${ix.programId})${out}${ix.flags.length ? ` [${ix.flags.join(", ")}]` : ""}\n`);
  }
  process.stdout.write(`Tracked outflow: ${result.trackedLamportOutflow} lamports (cap ${result.policy.maxTotalOutflowLamports})\n`);
  if (result.ok) {
    process.stdout.write(`PASS ${result.summary}\n`);
    return 0;
  }
  for (const v of result.violations) process.stderr.write(`BLOCK [${v.rule}] ${v.detail} (${v.theorem})\n`);
  process.stderr.write(`${result.summary}\n`);
  return 1;
}

function printUsage() {
  process.stdout.write(
    [
      "@leansvm/agent-guard (leansvm-guard)",
      "",
      "Usage:",
      "  leansvm-guard init [--dir <path>] [--write-hook] [--json]",
      "  leansvm-guard check [--dir <path>] [--files <a.lean,b.lean>] [--no-lake] [--json]",
      "  leansvm-guard scan [path] [--json]",
      "  leansvm-guard firewall <tx> [--encoding base64|base58|hex] [--signer <pubkey>] [--balance <lamports>]",
      "                 [--max-outflow <lamports>] [--min-rent <lamports>] [--allow <id,id>] [--track <pubkey,pubkey>]",
      "                 [--alts <tables.json>] [--request <request.json>] [--json]",
      "  leansvm-guard mcp",
      "",
    ].join("\n")
  );
}

const isMain =
  process.argv[1] &&
  path.resolve(process.argv[1]) === path.resolve(new URL(import.meta.url).pathname.replace(/^\/([A-Za-z]:)/, "$1"));

if (isMain) {
  const [command, ...rest] = process.argv.slice(2);
  if (command === "init") {
    process.exitCode = cmdInit(rest);
  } else if (command === "check") {
    process.exitCode = cmdCheck(rest);
  } else if (command === "scan") {
    process.exitCode = cmdScan(rest);
  } else if (command === "firewall") {
    process.exitCode = cmdFirewall(rest);
  } else if (command === "mcp") {
    cmdMcp();
  } else if (!command || command === "-h" || command === "--help" || command === "help") {
    printUsage();
  } else {
    process.stderr.write(`Unknown command: ${command}\n`);
    printUsage();
    process.exitCode = 1;
  }
}
