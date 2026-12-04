#!/usr/bin/env node
// Lean Directory MCP server over stdio. Errors go to stderr only; stdout carries MCP messages.
// SOLANA_RPC_URL (optional) picks the RPC for check_mint and check_program.
import { runStdio } from '../src/stdio.mjs';

runStdio(process.stdin, process.stdout, { env: process.env }).catch((err) => {
  process.stderr.write(`lean-directory mcp: ${err?.name ?? 'Error'}\n`);
  process.exitCode = 1;
});
