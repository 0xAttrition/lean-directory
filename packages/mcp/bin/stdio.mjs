#!/usr/bin/env node
// Lean Directory MCP server over stdio. Errors go to stderr only; stdout carries MCP messages.
// SOLANA_RPC_URL (optional) picks the RPC for check_mint and check_program.
import { runStdio } from '../src/stdio.mjs';
import { PROGRAMS_INDEX } from '../../../registry/programs.index.mjs';

runStdio(process.stdin, process.stdout, { env: process.env, entries: PROGRAMS_INDEX.entries }).catch((err) => {
  process.stderr.write(`lean-directory mcp: ${err?.name ?? 'Error'}\n`);
  process.exitCode = 1;
});
