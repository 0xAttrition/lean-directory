# @leansvm/mcp

An MCP server for the Lean Directory registry and its Solana checks. One tool table is served over two transports:

- Streamable HTTP at `https://lean.directory/mcp` (stateless, JSON responses, no session id, no SSE stream).
- stdio through `npx lean-solana mcp`, which keeps unsigned transactions on your machine.

It has no npm dependencies. Supported MCP protocol versions: `2025-06-18`, `2025-03-26` and `2024-11-05`.

The `/mcp` route ships in `apps/workbench/src/worker.mjs` and stdio ships as `lean-solana mcp`. Neither is deployed or published from this repository by CI.

## Add it to your client

### Claude Code

```bash
# remote
claude mcp add --transport http lean-directory https://lean.directory/mcp
# local stdio
claude mcp add lean-directory -- npx -y lean-solana mcp
```

### Cursor (`~/.cursor/mcp.json` or `.cursor/mcp.json`)

```json
{
  "mcpServers": {
    "lean-directory": { "url": "https://lean.directory/mcp" }
  }
}
```

```json
{
  "mcpServers": {
    "lean-directory": { "command": "npx", "args": ["-y", "lean-solana", "mcp"] }
  }
}
```

### VS Code (`.vscode/mcp.json`)

```json
{
  "servers": {
    "lean-directory": { "type": "http", "url": "https://lean.directory/mcp" }
  }
}
```

```json
{
  "servers": {
    "lean-directory": { "type": "stdio", "command": "npx", "args": ["-y", "lean-solana", "mcp"] }
  }
}
```

### Windsurf (`~/.codeium/windsurf/mcp_config.json`)

```json
{
  "mcpServers": {
    "lean-directory": { "serverUrl": "https://lean.directory/mcp" }
  }
}
```

### Claude Desktop (`claude_desktop_config.json`) and other stdio clients

```json
{
  "mcpServers": {
    "lean-directory": { "command": "npx", "args": ["-y", "lean-solana", "mcp"] }
  }
}
```

### Codex CLI (`~/.codex/config.toml`)

```toml
[mcp_servers.lean-directory]
command = "npx"
args = ["-y", "lean-solana", "mcp"]
```

For stdio, set `SOLANA_RPC_URL` in the server's environment to use your own RPC for `check_mint`, `check_program` and `verify_program` (mainnet-beta; `verify_program` on devnet always uses the public devnet endpoint). Without it they use the public mainnet endpoint. The other six tools work offline.

## Tools

Every tool description ends with its trust limit, so an agent sees it before calling.

| Tool | What it returns | Limit |
|---|---|---|
| `search_tools` | Registry entries matching `query`, `tier`, `category` | Core entries were built and kernel-checked by the registry CI; ecosystem entries are indexed from GitHub and were not built here. |
| `get_tool` | Full manifest for one `slug` | Same tier distinction. |
| `verify_tool` | The verification receipt: lake build exit code, theorem and sorry counts, axioms | Reports the last registry build; nothing is rebuilt. Ecosystem tools have no receipt. |
| `init_project` | The files of a starter project for `template` (one of `VALID_TEMPLATES` in `registry/templates.mjs`) | Files are returned, not written. Lake dependencies are pinned to a release tag and the lockfile records each library's source hash, but `lake build` does not check those hashes. Only `lake build` on your machine has the kernel check the code. |
| `diff_tool` | Releases between `from` and `to`, breaking flags, migration notes | Reads manifest changelogs; unindexed commits are not inspected. |
| `check_mint` | Live mint facts, Token-2022 extension scan, fee config status and flags. No overall pass or fail | Trusts the RPC node at the reported slot; a JS mirror computes the facts. The kernel checked the MintProof predicates on modeled layouts, not this mint, unless you compile the `includeLean` certificate. |
| `check_program` | Program status (same body as `GET /v1/programs/:programId`) | Trusts the RPC node's ProgramData and OtterSec's build service. Only a CI-reproduced attestation that matches the live deployment raises the status. |
| `verify_program` | The `lean-solana verify <programId>` report (same body as `GET /v1/verify/:programId`): deployed bytes and both hashes, who can change them, OtterSec and registry build matches, machine-checked facts by level, and what is not checked. Any program ID, `cluster` mainnet-beta or devnet | Trusts the RPC node for chain data. Nothing in it is a safety claim. |
| `check_transaction` | Firewall verdict `no_top_level_violation` or `block`, per-instruction flags, violations | Top-level instructions only; CPI inner instructions are not simulated. Lookup tables are never fetched over RPC on any transport; pass them in `addressLookupTables`. |

Results carry `structuredContent` and two text blocks: a one-paragraph summary, then the same structured result serialized as JSON, so clients that read only text (protocol versions before `2025-06-18`) still get every field, including `init_project` file contents. A tool that ran but failed (unknown slug, RPC down, a transaction that does not decode) answers with `isError: true`. A firewall `block` verdict is a successful check, not an error. An unknown tool, arguments that break the input schema (unknown or inherited property names such as `__proto__` included) or malformed `initialize` params answer with JSON-RPC error `-32602`; a malformed message envelope answers with `-32600`.

## Limits

- Message size: 128 KB per HTTP body (counted as it streams, so chunked bodies without `Content-Length` stop at the cap with `413`) and 128 KB per stdio line (a longer line is dropped unread and answered with `-32600`).
- Inputs: every string and array in every schema has a maximum length; unknown fields are rejected. `check_transaction` applies the `@leansvm/agent-guard` firewall limits (2,048-byte transaction, 16 lookup tables of up to 256 addresses, 16 tracked accounts, 64 allowed programs).
- HTTP: an unsupported `MCP-Protocol-Version` header gets `400`; a missing one is treated as `2025-03-26`. A browser `Origin` other than `https://lean.directory`, `http://localhost[:port]` or `http://127.0.0.1[:port]` gets `403`; requests with no `Origin` (CLI and agent clients) are allowed. `GET` gets `405`.
- Batches: JSON-RPC batches exist only in protocol `2025-03-26` (`2024-11-05` never had them and `2025-06-18` removed them). Over HTTP a batch of up to 16 messages is accepted when the `MCP-Protocol-Version` header is `2025-03-26` or absent; over stdio, only after `initialize` negotiated `2025-03-26`. Otherwise, or if the batch contains `initialize`, the answer is `-32600`.
- Hosted `check_mint` and `check_program` share the site's edge cache and upstream call budget with `/v1/mint` and `/v1/programs`, and hosted `verify_program` shares that budget with `/v1/verify`, so they can answer with a retry-later error under load.
- The configured RPC URL never appears in any tool output.

## Library use

```js
import { handleMcpRequest, handleMcpPreflight, runStdio } from '@leansvm/mcp';

// Worker: OPTIONS /mcp and POST /mcp
return handleMcpRequest(request, env, { readJsonLimited, fetchImpl: budgetedFetch, cache: caches.default, entries });

// stdio
await runStdio(process.stdin, process.stdout, { env: process.env });
```

`readJsonLimited` (from `apps/workbench/src/body-limit.mjs`) and the budgeted fetch (from `upstream-budget.mjs`) are injected, so this package imports nothing from `apps/workbench`.

## Tests

```bash
node --test packages/mcp/test/mcp.test.mjs
```

All upstream calls are mocked.
