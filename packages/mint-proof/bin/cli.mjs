#!/usr/bin/env node
import { spawnSync } from 'node:child_process';
import { existsSync, writeFileSync } from 'node:fs';
import { homedir } from 'node:os';
import { delimiter, join, resolve } from 'node:path';
import { DEFAULT_RPC_URL, PRESET_MINTS, inspectLiveMint } from '../src/index.mjs';

function printUsage() {
  console.log(`Usage: leansvm-mint-proof <mint-address|preset> [options]

Presets: USDC, BONK, JUP, WIF

Options:
  --rpc <url>          Solana JSON-RPC URL (default: ${DEFAULT_RPC_URL})
  --fee-config <addr>  Check this address as the pump.fun SharingConfig (default: the
                       canonical ["sharing-config", mint] PDA; any other address is invalid)
  --strict             No cached-snapshot fallback for presets when RPC fails
  --emit-lean <path>   Write the generated standalone Lean 4 certificate to <path>
  --verify             Compile the certificate with the local Lean kernel
  --json               Print machine-readable JSON report (CI mode)
  -h, --help           Show this help message`);
}

function resolvePresetOrAddress(arg) {
  const upper = arg.toUpperCase();
  for (const preset of Object.values(PRESET_MINTS)) {
    if (preset.symbol === upper) {
      return preset.mint;
    }
  }
  return arg;
}

function resolveLeanBinary() {
  if (process.env.LEAN_BIN && existsSync(process.env.LEAN_BIN)) {
    return process.env.LEAN_BIN;
  }
  const elanDir = join(homedir(), '.elan', 'bin');
  const candidates =
    process.platform === 'win32'
      ? [join(elanDir, 'lean.exe'), join(elanDir, 'lean')]
      : [join(elanDir, 'lean')];
  for (const candidate of candidates) {
    if (existsSync(candidate)) {
      return candidate;
    }
  }
  return 'lean';
}

function verifyWithLeanKernel(leanSource) {
  const leanBin = resolveLeanBinary();
  const elanDir = join(homedir(), '.elan', 'bin');
  const currentPath = process.env.PATH ?? '';
  const nextPath = existsSync(elanDir) ? `${elanDir}${delimiter}${currentPath}` : currentPath;

  const startNs = process.hrtime.bigint();
  const proc = spawnSync(leanBin, ['--stdin'], {
    input: leanSource,
    encoding: 'utf8',
    env: {
      ...process.env,
      PATH: nextPath
    }
  });
  const elapsedMs = Number(process.hrtime.bigint() - startNs) / 1e6;

  return {
    verified: proc.status === 0 && !proc.error,
    exitCode: proc.status ?? -1,
    elapsedMs: Math.round(elapsedMs * 10) / 10,
    leanBin,
    stdout: (proc.stdout || '').trim(),
    stderr: (proc.stderr || '').trim(),
    error: proc.error ? proc.error.message : null
  };
}

async function main() {
  const args = process.argv.slice(2);
  if (args.length === 0 || args.includes('-h') || args.includes('--help')) {
    printUsage();
    process.exit(args.length === 0 ? 1 : 0);
  }

  let mintArg = null;
  let rpcUrl = DEFAULT_RPC_URL;
  let emitLeanPath = null;
  let feeConfigAddress = null;
  let jsonOutput = false;
  let verifyKernel = false;
  let strict = false;

  for (let i = 0; i < args.length; i++) {
    const a = args[i];
    if (a === '--rpc' && i + 1 < args.length && !args[i + 1].startsWith('--')) {
      rpcUrl = args[++i];
    } else if (a === '--emit-lean' && i + 1 < args.length && !args[i + 1].startsWith('--')) {
      emitLeanPath = args[++i];
    } else if (a === '--fee-config' && i + 1 < args.length && !args[i + 1].startsWith('--')) {
      feeConfigAddress = args[++i];
    } else if (a === '--strict') {
      strict = true;
    } else if (a === '--verify') {
      verifyKernel = true;
    } else if (a === '--json') {
      jsonOutput = true;
    } else if (!a.startsWith('-') && !mintArg) {
      mintArg = a;
    } else {
      console.error(['--rpc', '--emit-lean', '--fee-config'].includes(a) ? `${a} needs a value` : `Unknown argument: ${a}`);
      printUsage();
      process.exit(1);
    }
  }

  if (!mintArg) {
    console.error('Missing mint address.');
    printUsage();
    process.exit(1);
  }

  const mintAddress = resolvePresetOrAddress(mintArg);
  const report = await inspectLiveMint(mintAddress, {
    rpcUrl,
    feeConfigAddress,
    fallback: strict ? 'none' : 'snapshot'
  });

  if (!report.ok) {
    if (jsonOutput) {
      console.log(JSON.stringify(report, null, 2));
    } else {
      console.error(`Error: ${report.error}`);
    }
    process.exit(1);
  }

  if (emitLeanPath) {
    const absPath = resolve(emitLeanPath);
    writeFileSync(absPath, report.leanSource, 'utf8');
  }

  let verification = null;
  if (verifyKernel) {
    verification = verifyWithLeanKernel(report.leanSource);
    report.verification = verification;
  }

  if (jsonOutput) {
    console.log(JSON.stringify(report, null, 2));
    if (verification && !verification.verified) {
      process.exit(1);
    }
    return;
  }

  const { mint, extensions: ext, pumpFeeSharing: fee } = report;
  console.log(`Mint:     ${report.address}`);
  console.log(`Program:  ${report.program}`);
  console.log(`Slot:     ${report.slot ?? 'unknown'}${report.epoch !== null ? ` (epoch ${report.epoch})` : ''}`);
  console.log(`Source:   ${report.source}`);
  console.log(`Supply:   ${mint.supply} (decimals=${mint.decimals})`);
  console.log(`Mint authority:   ${mint.mintAuthorityRevoked ? 'revoked' : mint.mintAuthority}`);
  console.log(`Freeze authority: ${mint.freezeAuthorityRevoked ? 'revoked' : mint.freezeAuthority}`);
  console.log(`Extensions:       ${report.extensionScanStatus} (${ext.all.map((e) => `${e.name}#${e.type}`).join(', ') || 'none'})`);
  if (ext.transferFee.present) {
    const f = (x) => (x ? `${x.transferFeeBps} bps, max ${x.maximumFee}, from epoch ${x.epoch}` : 'n/a');
    console.log(`Transfer fee:     active ${f(ext.transferFee.activeFee)}; older ${f(ext.transferFee.olderFee)}; newer ${f(ext.transferFee.newerFee)}`);
  }
  console.log(`Fee sharing:      ${fee.status}${fee.reason ? ` (${fee.reason})` : ''} at ${fee.checkedAddress}`);
  console.log('');
  console.log('Flags (facts read from the account; the RPC data is trusted):');
  if (report.flags.length === 0) console.log('  none');
  for (const f of report.flags) {
    console.log(`  [${f.severity}] ${f.id}: ${f.detail} (${f.theorem})`);
  }
  if (emitLeanPath) {
    console.log('');
    console.log(`Wrote standalone Lean 4 certificate to ${resolve(emitLeanPath)}`);
  }
  if (verification) {
    const badge = verification.verified ? '[VERIFIED]' : '[FAILED]';
    console.log('');
    console.log(
      `Lean 4 Kernel: ${badge} exit=${verification.exitCode} elapsed=${verification.elapsedMs}ms (${verification.leanBin})`
    );
    if (verification.error) {
      console.error(`  Kernel error: ${verification.error}`);
    }
    if (verification.stderr) {
      console.error(verification.stderr);
    }
    if (!verification.verified) {
      process.exit(1);
    }
  }
}

main().catch((err) => {
  console.error(err instanceof Error ? err.message : String(err));
  process.exit(1);
});
