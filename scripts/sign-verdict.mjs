#!/usr/bin/env node
// Signs a passing bounty pull request with the checker key, on Kay's machine, after he has reviewed it. CI never
// holds this key (docs/bounties/PAYOUTS.md). Nothing is taken from CI artifacts: every signed field
// is read here from GitHub's API and the chain, and the data-only checks are run again here. The key file is read
// into memory only; it is never printed, logged or written anywhere else.
//
//   node scripts/sign-verdict.mjs keygen <key-file>     new checker key (PKCS8, base64, mode 600); prints the public key
//   node scripts/sign-verdict.mjs pubkey <key-file>     the public key (base64) for X402_CHECKER_PUBKEY
//   node scripts/sign-verdict.mjs pr <number> --key <key-file> --reviewed <number> [--over <pr>...] [--repo owner/name]
//        the beta cohort is always read (PUBLIC_OPENS_AT decides per proof whether it applies). --over <pr>: an earlier
//        open pull request for the same bounty that Kay has ruled out (otherwise it must be decided first, rule 3). Needs `gh` signed in (read-only API calls).
//   node scripts/sign-verdict.mjs rehearsal <record.json> --key <key-file> --reviewed rehearsal
//        the record `node scripts/x402-mainnet.mjs rehearsal` writes
// Writes the signed entry to registry/bounty-verdicts.json.
import { spawnSync } from 'node:child_process';
import { chmodSync, existsSync, readFileSync, renameSync, rmSync, writeFileSync } from 'node:fs';
import { takeLock } from '../packages/x402-payout/src/agent.mjs';
import { dirname, join, resolve } from 'node:path';
import { fileURLToPath, pathToFileURL } from 'node:url';
import { parseArgs } from 'node:util';
import { signVerdict, verifyVerdict, checkVerdictShape, sameJson, sha256Hex, MAINNET, isSelfTest, selfTestWalletOk, SELF_TEST_WALLETS } from '../packages/x402-payout/src/order.mjs';
import { verdictFields, checkPayout, checkPayoutAccount, staticChecks, openBounty, pushedAtFromSuites, repoOwner, ID, LDR_MINT, LDR_DECIMALS, NETWORK } from './check-bounty.mjs';
import { PUBLIC_OPENS_AT, findBounty } from '../registry/bounties.mjs';
import { inBeta } from './check-bounty.mjs';
import { readVerdict } from './bounty-comment.mjs';

const ROOT = resolve(dirname(fileURLToPath(import.meta.url)), '..');
export const VERDICTS = join(ROOT, 'registry', 'bounty-verdicts.json');
export const REPO = 'kaylum54/lean-directory';
export const COHORT_REPO = 'kaylum54/lean-beta-cohort';
// A self-test pays a small amount Kay names. The finished b-rehearsal kept its limit of 1,000 $LDR; every later one
// (b-rehearsal-2 to -99) pays at most 1 $LDR, as the fund policy says (dated decision of 12 Dec 2026).
export const REHEARSAL_MAX = 1_000_000_000n;
export const SELF_TEST_MAX = 1_000_000n;
export const selfTestMax = (id) => (id === 'b-rehearsal' ? REHEARSAL_MAX : SELF_TEST_MAX);
const DAY = 86_400_000;

const b64 = (bytes) => Buffer.from(bytes).toString('base64');

export async function loadCheckerKey(path) {
  const pkcs8 = Buffer.from(readFileSync(path, 'utf8').trim(), 'base64');
  const jwk = await crypto.subtle.exportKey('jwk', await crypto.subtle.importKey('pkcs8', pkcs8, 'Ed25519', true, ['sign']));
  pkcs8.fill(0);
  // Re-imported as non-extractable: from here on only signing is possible. jwk.x is the public half.
  return { privateKey: await crypto.subtle.importKey('jwk', jwk, 'Ed25519', false, ['sign']), publicKey: b64(Buffer.from(jwk.x, 'base64url')) };
}

export async function keygen(path) {
  if (existsSync(path)) throw new Error(`${path} exists; refusing to overwrite a key`);
  const k = await crypto.subtle.generateKey('Ed25519', true, ['sign', 'verify']);
  writeFileSync(path, b64(await crypto.subtle.exportKey('pkcs8', k.privateKey)), { mode: 0o600 });
  chmodSync(path, 0o600);
  return b64(await crypto.subtle.exportKey('raw', k.publicKey));
}

/** Read-only GitHub API through Kay's `gh` login. */
export const ghApi = (path) => {
  const r = spawnSync('gh', ['api', path], { encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 });
  if (r.status !== 0) throw new Error(`gh api ${path} failed: ${(r.stderr || r.error?.message || '').trim()}`);
  return JSON.parse(r.stdout);
};
/** A GitHub write (POST, PUT) through `gh`, signed in as Kay. Only the auto run uses it (approve, publish). */
export const ghWrite = (method, path, body) => {
  const r = spawnSync('gh', ['api', '-X', method, path, ...(body ? ['--input', '-'] : [])], { input: body ? JSON.stringify(body) : undefined, encoding: 'utf8', maxBuffer: 16 * 1024 * 1024 });
  if (r.status !== 0) throw new Error(`gh api -X ${method} ${path} failed: ${(r.stderr || r.error?.message || '').trim()}`);
  return r.stdout.trim() ? JSON.parse(r.stdout) : null;
};

/**
 * The record for pull request `pr`, built from GitHub's API alone: head commit, solver id, login and account age,
 * pushedAt (check suites, never before the bounty opened), the exact Proof.lean and PAYOUT.txt bytes at the head commit
 * (from the same URL the Worker will fetch), the data-only checks run again here, and both CI jobs' own conclusions on
 * that commit: the audit (verify-bounty.yml) and the trusted gate (verify-bounty-gate.yml, base-branch code).
 * The files are that commit's own diff against the pull request's base commit, so a head that moves while this runs cannot
 * pair one commit's files with another. pushedAt is never before the pull request itself was opened: a suite the same
 * commit got in another context does not rank this submission.
 */
export async function recordFromGitHub({ pr, repo = REPO, bounties, api = ghApi, fetchImpl = fetch, payToCheck = checkPayoutAccount, now = () => new Date().toISOString(), verdictOf = readVerdict }) {
  const p = api(`repos/${repo}/pulls/${pr}`);
  if (p.state !== 'open' || p.base?.ref !== 'main') throw new Error(`#${pr} is ${p.state} against ${p.base?.ref}; only open pull requests to main are signed`);
  const sha = p.head?.sha;
  if (!/^[0-9a-f]{40}$/.test(sha ?? '')) throw new Error(`#${pr} has no head commit`);
  if (!/^[0-9a-f]{40}$/.test(p.base?.sha ?? '') || Number.isNaN(Date.parse(p.created_at ?? ''))) throw new Error(`#${pr} has no base commit or creation time`);
  const files = api(`repos/${repo}/compare/${p.base.sha}...${sha}`).files ?? [];
  const id = files[0]?.filename?.split('/')[1];
  const want = [`bounties/${id}/PAYOUT.txt`, `bounties/${id}/Proof.lean`];
  const got = files.map((f) => f.filename).sort();
  if (!ID.test(id ?? '') || JSON.stringify(got) !== JSON.stringify(want) || files.some((f) => !['added', 'modified'].includes(f.status))) {
    throw new Error(`#${pr} must change exactly ${want.join(' and ')}; it changes ${got.join(', ')}`);
  }
  const open = openBounty(bounties, id);
  if (open.error) throw new Error(open.error);
  const raw = async (file) => {
    const url = `https://raw.githubusercontent.com/${repo}/${sha}/bounties/${id}/${file}`;
    const r = await fetchImpl(url);
    if (!r.ok) throw new Error(`${url} answered ${r.status}`);
    return { url, bytes: new Uint8Array(await r.arrayBuffer()) };
  };
  const proof = await raw('Proof.lean');
  const payout = await raw('PAYOUT.txt');
  const text = (b) => new TextDecoder('utf-8', { fatal: true }).decode(b);
  const checks = staticChecks(open.bounty, text(proof.bytes), text(payout.bytes));
  const bad = checks.find((c) => c.ok !== true);
  if (bad) throw new Error(`check ${bad.name} fails here: ${bad.reason}`);
  const payTo = checks.find((c) => c.name === 'payout').address;
  const onChain = await payToCheck(payTo);
  if (!onChain.ok) throw new Error(`payTo: ${onChain.reason}`);
  const { audit, gate } = bountyJobs(api, repo, sha);
  if (audit?.conclusion !== 'success') throw new Error(`the audit job on ${sha} is ${audit ? audit.conclusion ?? audit.status : 'missing'}; only a passed audit is signed`);
  if (gate?.conclusion !== 'success') throw new Error(`the gate job on ${sha} is ${gate ? gate.conclusion ?? gate.status : 'missing'}; the trusted gate must pass on the same commit`);
  // A bounty reopened after a pause may have a new pin: only runs against the reopened entry count.
  const re = open.bounty.reopened;
  if (re && ![audit, gate].every((j) => Date.parse(j.started_at) >= Date.parse(re))) throw new Error(`the audit or gate run on ${sha} started before ${id} reopened (${re}); close and reopen the pull request for a fresh run`);
  const tm = trustedRunError(open.bounty, sha, audit, verdictOf, repo);
  if (tm) throw new Error(tm);
  const user = api(`user/${p.user.id}`);
  // Ranked from the latest of: the commit's first check suite, the bounty's opening (none could pass before) and this pull
  // request's creation (rule 3 orders submissions, and this one did not exist before).
  const suite = pushedAtFromSuites(api(`repos/${repo}/commits/${sha}/check-suites?per_page=100`), sha);
  const at = Math.max(Date.parse(suite), Date.parse(p.created_at), Date.parse(open.bounty.opened ?? '') || 0);
  const pushedAt = new Date(at).toISOString().replace('.000Z', 'Z');
  return {
    bounty: id, proofSha256: await sha256Hex(proof.bytes), proofUrl: proof.url, commit: sha, pushedAt,
    pr: Number(pr), userId: p.user.id, login: p.user.login, accountCreatedAt: user.created_at, payTo, network: NETWORK, checkedAt: audit.completed_at ?? now(),
  };
}

const latestRun = (runs, name) => runs.filter((r) => r.name === name && r.app?.slug === 'github-actions').sort((a, b) => Date.parse(b.started_at) - Date.parse(a.started_at))[0];

/** The bounty workflows by job: a job counts only from its own workflow file and event (verify-listing.yml also has an
 *  `audit` job, and runs on workflow_dispatch). */
const JOBS = { audit: ['.github/workflows/verify-bounty.yml', 'pull_request'], gate: ['.github/workflows/verify-bounty-gate.yml', 'pull_request_target'] };

/** The audit run on `sha` must have trusted exactly what the entry trusts now (fund policy, 17 Dec 2026), read from
 *  that run's own verdict (the audit job runs no pull request code), for every entry: an entry that trusts no module
 *  refuses a run whose verdict carries trustedModules (the entry dropped them after the run); an entry that trusts
 *  modules refuses a run with another module list, count or digest, or an unreadable verdict. An entry that trusts
 *  nothing and whose verdict cannot be read keeps today's behaviour (null). A GitHub re-run reads the same entry, so
 *  each refusal asks for a fresh run. */
export function trustedRunError(b, sha, audit, verdictOf, repo = REPO) {
  let v = null;
  try { v = audit?.workflow_run_id ? verdictOf(repo, audit.workflow_run_id) : null; } catch (e) { if (b.trusted_native_modules) throw e; }
  const tm = v?.record?.commit === sha ? v.checks?.find((c) => c?.name === 'axioms')?.trustedModules : null;
  const used = Array.isArray(tm?.modules) ? tm.modules.map((m) => m?.module).sort() : null;
  const fresh = 'close and reopen the pull request (or push again) for a fresh run; a re-run reads the same entry';
  if (!b.trusted_native_modules) return tm ? `the audit on ${sha} trusted ${used ? used.join(', ') : 'native_decide modules'}; ${b.id} now trusts none: ${fresh}` : null;
  const now = [...b.trusted_native_modules].sort();
  if (!used || JSON.stringify(used) !== JSON.stringify(now) || tm.count !== b.trusted_native_axioms || tm.digest !== b.trusted_native_digest) {
    return `the audit on ${sha} trusted ${used ? `${used.join(', ')} (${tm.count} axioms, digest ${tm.digest})` : 'an unknown module list'}; ${b.id} now trusts ${now.join(', ')} (${b.trusted_native_axioms} axioms, digest ${b.trusted_native_digest}): ${fresh}`;
  }
  return null;
}

/** The latest audit and gate runs on `sha`, each from a check suite whose workflow run is that job's own file and event. */
export function bountyJobs(api, repo, sha) {
  const wf = api(`repos/${repo}/actions/runs?head_sha=${sha}&per_page=100`).workflow_runs ?? [];
  const runs = api(`repos/${repo}/commits/${sha}/check-runs?per_page=100`).check_runs ?? [];
  const pick = (name) => {
    const [path, event] = JOBS[name];
    const suites = new Set(wf.filter((w) => w.head_sha === sha && w.path?.split('@')[0] === path && w.event === event).map((w) => w.check_suite_id));
    const r = latestRun(runs.filter((x) => suites.has(x.check_suite?.id)), name);
    return r && { ...r, workflow_run_id: wf.find((w) => w.check_suite_id === r.check_suite?.id)?.id ?? null };
  };
  return { audit: pick('audit'), gate: pick('gate') };
}

/**
 * Rule 3 over every open pull request, not only the signed ones: open pull requests for the same bounty, pushed before
 * `record`, whose audit passed or has not finished, and that have no verdict yet. Each must be decided first (signed,
 * or ruled out with --over). Reads every page of open pull requests. preflight runs it again at payment time.
 * A pull request pushed during the beta by an author outside the cohort is never payable then, so it is skipped while the
 * beta runs and ranks from the opening after it (as signRecord signs it). An audit that started before the bounty
 * `reopened` is not a decision: that pull request must be run again first. An author under 30 days old at push time
 * after the opening is never signed (rule 10), so is skipped too.
 */
export function earlierOpen({ record, repo = REPO, api = ghApi, existing = [], over = [], opensAt = PUBLIC_OPENS_AT, reopened = findBounty(record.bounty)?.reopened ?? null,
  bounty = findBounty(record.bounty) }) {
  const out = [];
  const author = bounty ? repoOwner(bounty) : null;
  let cohort = null;
  const open = [];
  for (let page = 1, list; !list || list.length === 100; page++) open.push(...(list = api(`repos/${repo}/pulls?state=open&per_page=100&page=${page}`)));
  for (const q of open) {
    if (q.number === record.pr || over.includes(String(q.number)) || existing.some((v) => v.bounty === record.bounty && v.pr === q.number)) continue;
    const files = api(`repos/${repo}/pulls/${q.number}/files?per_page=100`);
    if (!files.some((f) => f.filename?.startsWith(`bounties/${record.bounty}/`))) continue;
    // Rule 11: the target repository's author never blocks the earliest eligible proof.
    if (author && String(q.user?.login ?? '').toLowerCase() === author) continue;
    // A GitHub error here throws (money review F3: read as "pushed after", it skipped rule 3); only "no suite yet" skips.
    const suites = api(`repos/${repo}/commits/${q.head.sha}/check-suites?per_page=100`);
    let at;
    try { at = pushedAtFromSuites(suites, q.head.sha); } catch { continue; } // no suite yet: pushed after
    // Ranked as recordFromGitHub ranks (F9): never before the pull request was opened or the bounty opened.
    at = new Date(Math.max(Date.parse(at), Date.parse(q.created_at ?? '') || 0, Date.parse(bounty?.opened ?? '') || 0)).toISOString();
    if (inBeta(at, opensAt) && !(cohort ??= cohortIds(api)).has(q.user?.id)) {
      if (opensAt == null) continue;
      at = opensAt;
    }
    if (Date.parse(at) >= Date.parse(record.pushedAt)) continue;
    const { audit, gate } = bountyJobs(api, repo, q.head.sha);
    // A failed gate is decided like a failed audit: its held audit is never approved, so it would wait for ever (PO-4).
    // Only a gate run since the bounty reopened decides (PO2-1): one that failed while it was paused is checked again.
    if (gate?.status === 'completed' && gate.conclusion !== 'success' && !(reopened != null && !(Date.parse(gate.started_at) >= Date.parse(reopened)))) continue;
    const stale = reopened != null && audit != null && !(Date.parse(audit.started_at) >= Date.parse(reopened));
    if (!(!audit || stale || audit.status !== 'completed' || audit.conclusion === 'success')) continue;
    // Rule 10 as signRecord applies it: an account under 30 days old at `at` is never signed, so it never blocks.
    // Read only for a pull request that would block (PO-5).
    if (!inBeta(at, opensAt) && (Date.parse(at) - Date.parse(api(`user/${q.user?.id}`).created_at)) / DAY < 30) continue;
    out.push(q.number);
  }
  return out;
}

/** Beta cohort: the GitHub user ids of the cohort repository's collaborators (the private beta tooling adds them). */
export const cohortIds = (api = ghApi) => new Set(api(`repos/${COHORT_REPO}/collaborators?per_page=100`).map((u) => u.id));

/**
 * The checks between a record and a signature. The reviewer names the pull request they read; the solver must be
 * eligible, judged by its push time (inBeta): a proof pushed in the beta needs a cohort member, whatever the account's age,
 * and `cohort` null refuses everyone; once PUBLIC_OPENS_AT is set, a non-member's proof pushed before it is signed with
 * pushedAt moved to the opening, so it never outranks the beta's proofs. A proof pushed after the opening needs an account
 * 30 days old at push time (rule 10). The verdict must be for
 * $LDR on mainnet at the bounty's current reward_ldr; payTo must be a wallet. Returns the signed verdict.
 */
export async function signRecord({ record, bounties, key, reviewed, existing = [], cohort = null, payToCheck = checkPayoutAccount, opensAt = PUBLIC_OPENS_AT }) {
  // Only the verdict that is signed decides the branch: a top-level field is not covered by the signature.
  const rehearsal = isSelfTest(record?.verdict?.bounty);
  if (!rehearsal && record?.rehearsal) throw new Error('a record marked rehearsal must carry a self-test verdict (b-rehearsal or b-rehearsal-2 to -99)');
  const v = rehearsal ? record.verdict : verdictFields(record, bounties.bounties.find((x) => x.id === record?.bounty));
  checkVerdictShape(v);
  if (v.network !== MAINNET || v.mint !== LDR_MINT || v.decimals !== LDR_DECIMALS) throw new Error('the verdict is not for $LDR on Solana mainnet');
  if (rehearsal) {
    if (record.rehearsal !== true || reviewed !== 'rehearsal') throw new Error(`a ${v.bounty} verdict needs a rehearsal record and --reviewed rehearsal`);
    // No pull request or solver: with "already signed" keyed on (bounty, pr), this makes one verdict per self-test id.
    if (v.pr !== 0 || v.userId !== 0 || v.login !== 'rehearsal') throw new Error(`a ${v.bounty} verdict has pr 0, userId 0 and login rehearsal (no pull request, no solver)`);
    if (!selfTestWalletOk(v.payTo)) throw new Error(`payTo ${v.payTo} is not a fund-controlled self-test wallet (${SELF_TEST_WALLETS.join(', ')})`);
    const max = selfTestMax(v.bounty);
    if (BigInt(v.amount) > max) throw new Error(`the rehearsal amount is over ${max} raw units (${max === SELF_TEST_MAX ? '1' : '1,000'} $LDR)`);
  } else {
    if (reviewed !== String(v.pr)) throw new Error(`--reviewed must name the pull request this record is for (#${v.pr}): a human reviews it before anything is signed`);
    const b = bounties.bounties.find((x) => x.id === v.bounty);
    if (!b || !['open', 'in-progress'].includes(b.status)) throw new Error(`${v.bounty} is not an open bounty`);
    if (v.login.toLowerCase() === repoOwner(b)) throw new Error(`${v.login} (${v.userId}) is the author of the target repository ${b.repo}, and is not paid for ${v.bounty} (rule 11)`);
    if (inBeta(v.pushedAt, opensAt) && !cohort?.has(v.userId)) {
      // Before the opening instant the beta still runs, whatever opensAt says (money review PO-1).
      if (opensAt == null || Date.now() < Date.parse(opensAt)) throw new Error(`${v.login} (${v.userId}) is not in the beta cohort${cohort ? '' : ' (no cohort list was read)'}`);
      v.pushedAt = new Date(Date.parse(opensAt)).toISOString().replace('.000Z', 'Z');
    }
    if (!inBeta(v.pushedAt, opensAt) && (Date.parse(v.pushedAt) - Date.parse(v.accountCreatedAt)) / DAY < 30) throw new Error(`${v.login} (${v.userId}) is not eligible: the account was under 30 days old at push time (rule 10)`);
  }
  const shape = checkPayout(v.payTo);
  if (!shape.ok) throw new Error(`payTo: ${shape.reason}`);
  const onChain = await payToCheck(v.payTo);
  if (!onChain.ok) throw new Error(`payTo: ${onChain.reason}`);
  // Per pull request, not per proof hash: a byte-identical copy signed first must not lock out the earlier solver (rule 3).
  if (existing.some((x) => x.bounty === v.bounty && x.pr === v.pr)) throw new Error(`${v.bounty} #${v.pr} is already signed`);
  const signed = await signVerdict(v, key.privateKey);
  if (!(await verifyVerdict(signed, key.publicKey)) || !sameJson({ ...signed, sig: undefined }, { ...v, sig: undefined })) throw new Error('the signature does not verify under the key just used');
  return signed;
}

/**
 * Approve every held Verify bounty run (GitHub holds outside contributors' runs) whose commit passed the trusted gate:
 * verify-bounty-gate.yml runs base-branch code and passes only a pull request that changes exactly one bounty's
 * Proof.lean and PAYOUT.txt, so the approved run executes the base branch's workflow and checker, never the pull
 * request's. The submission's Lean code runs in the proof job as for any approved run (no secrets).
 */
export function approveGatedRuns({ repo = REPO, api = ghApi, write = ghWrite, log = console.log }) {
  // Every page first (GitHub held 209 runs on 15 Dec; page one alone left the oldest, the ones rule 3 waits on, held), then approve.
  const held = [];
  for (let page = 1, list; !list || list.length === 100; page++) held.push(...(list = api(`repos/${repo}/actions/runs?status=action_required&per_page=100&page=${page}`).workflow_runs ?? []));
  for (const w of held) {
    if (w.path?.split('@')[0] !== JOBS.audit[0] || w.event !== JOBS.audit[1] || !/^[0-9a-f]{40}$/.test(w.head_sha ?? '')) continue;
    if (bountyJobs(api, repo, w.head_sha).gate?.conclusion !== 'success') continue;
    write('POST', `repos/${repo}/actions/runs/${w.id}/approve`);
    log(`approved Verify bounty run ${w.id} on ${w.head_sha.slice(0, 8)} (its gate passed)`);
  }
}

// signRecord's refusals that make a pull request unpayable (rules 10 and 11, the beta cohort): the auto signer rules it
// out as --over would and looks at the next one. Any other refusal waits for Kay.
const RULED_OUT_RECHECK_MS = 6 * 60 * 60 * 1000;
const INELIGIBLE = /is not in the beta cohort|is not eligible: the account|is not paid for/;

/** Append one verdict under `${file}.lock`, read again just before the write (money review F5: a verdict Kay signed by
 *  hand meanwhile is kept). Refuses a second verdict for the same bounty and pull request. */
export function appendVerdict(file, v) {
  const lock = `${file}.lock`;
  for (let i = 0; !takeLock(lock); i++) {
    if (i >= 50) throw new Error(`${lock} is held: another signer is writing ${file}`);
    Atomics.wait(new Int32Array(new SharedArrayBuffer(4)), 0, 0, 200);
  }
  try {
    const now = existsSync(file) ? JSON.parse(readFileSync(file, 'utf8')).verdicts : [];
    if (now.some((x) => x.bounty === v.bounty && x.pr === v.pr)) throw new Error(`${v.bounty} #${v.pr} is already signed`);
    writeVerdicts(file, [...now, v]);
    return [...now, v];
  } finally { rmSync(lock, { force: true }); }
}

/**
 * The auto signer (Kay's decision of 14 Dec 2026): for each open bounty not in `skip` (paid ones), every pull request
 * whose audit and gate passed is signed in push order once rule 3 is settled for it (no earlier pull request
 * undecided), with every check the `pr` command runs. The payer then pays only the policy winner over all of them
 * (rules 3, 8, 10, 11), so a solver queued by rule 8 does not shut out a later one (money review F2). Returns the
 * verdicts it signed. The payout still waits the auto run's window (veto).
 * `ruledOut` (kept by the caller between runs) remembers each pull request ruled out as ineligible, with its head commit:
 * it is not checked again until it is pushed to or RULED_OUT_RECHECK_MS passes (eligibility can change with time), and
 * still counts as decided for rule 3. Without it every run re-checked every ineligible pull request (15 Dec: 25 minutes).
 */
export async function autoSign({ bounties, key, file = VERDICTS, repo = REPO, api = ghApi, fetchImpl = fetch, payToCheck = checkPayoutAccount, log = console.log, skip = new Set(), ruledOut = {}, now = Date.now, verdictOf = readVerdict }) {
  const open = bounties.bounties.filter((b) => ['open', 'in-progress'].includes(b.status) && b.reward_ldr != null && !skip.has(b.id));
  if (!open.length) return [];
  const prs = [];
  for (let page = 1, list; !list || list.length === 100; page++) prs.push(...(list = api(`repos/${repo}/pulls?state=open&per_page=100&page=${page}`)));
  const read = () => (existsSync(file) ? JSON.parse(readFileSync(file, 'utf8')).verdicts : []);
  const signedAlready = new Set(read().map((v) => `${v.bounty} ${v.pr}`));
  const byBounty = {};
  const knownOver = {};
  const head = {};
  let cohort = null;
  let invited = null;
  for (const [k, r] of Object.entries(ruledOut)) if (!(now() - r.at < RULED_OUT_RECHECK_MS)) delete ruledOut[k];
  // A cohort ruling ends as soon as the author is invited or joins (money review of 2091c48, F1 and F2): 2 calls a run.
  if (Object.values(ruledOut).some((r) => r.userId != null)) {
    cohort ??= cohortIds(api);
    invited ??= new Set(api(`repos/${COHORT_REPO}/invitations?per_page=100`).map((i) => i.invitee?.id));
    for (const [k, r] of Object.entries(ruledOut)) if (r.userId != null && (cohort.has(r.userId) || invited.has(r.userId))) delete ruledOut[k];
  }
  for (const q of prs) {
    const files = api(`repos/${repo}/pulls/${q.number}/files?per_page=100`);
    const id = files[0]?.filename?.split('/')[1];
    if (!(open.some((b) => b.id === id) && files.every((f) => f.filename?.startsWith(`bounties/${id}/`)) && !signedAlready.has(`${id} ${q.number}`))) continue;
    head[q.number] = q.head?.sha;
    if (q.head?.sha && ruledOut[`${id} ${q.number}`]?.sha === q.head.sha) (knownOver[id] ??= []).push(String(q.number));
    else (byBounty[id] ??= []).push(q);
  }
  const signed = [];
  for (const b of open) {
    const passed = [];
    for (const q of byBounty[b.id] ?? []) {
      const { audit, gate } = bountyJobs(api, repo, q.head.sha);
      if (audit?.conclusion === 'success' && gate?.conclusion === 'success') passed.push(q.number);
    }
    if (!passed.length) continue;
    const known = knownOver[b.id] ?? [];
    // One bad record no longer stops the bounty (PO-6); it stays unsigned, so rule 3 still holds every later one behind it.
    const settled = await Promise.allSettled(passed.map((pr) => recordFromGitHub({ pr, repo, bounties, api, fetchImpl, payToCheck, verdictOf })));
    settled.forEach((r, i) => r.status === 'rejected' && log(`${b.id}: #${passed[i]} not signed, Kay decides: ${r.reason?.message ?? r.reason}`));
    const records = settled.filter((r) => r.status === 'fulfilled').map((r) => r.value);
    if (!records.length) continue;
    records.sort((x, y) => Date.parse(x.pushedAt) - Date.parse(y.pushedAt) || x.pr - y.pr);
    const over = [...known];
    for (const record of records) {
      let earlier;
      try { earlier = earlierOpen({ record, repo, api, existing: read(), over, reopened: b.reopened ?? null, bounty: b }); }
      catch (e) { log(`${b.id}: #${record.pr} not signed, rule 3 unread: ${e.message}`); break; }
      if (earlier.length) { log(`${b.id}: #${record.pr} passed; waiting for #${earlier.join(', #')} (pushed earlier, not decided)`); break; }
      try {
        const v = await signRecord({ record, bounties, key, reviewed: String(record.pr), existing: read(), cohort: (cohort ??= cohortIds(api)), payToCheck });
        appendVerdict(file, v);
        signed.push(v);
        log(`${b.id}: SIGNED #${v.pr} by ${v.login}, ${v.amount} raw $LDR to ${v.payTo}${over.length ? ` (ruled out #${over.join(', #')})` : ''}`);
      } catch (e) {
        if (!INELIGIBLE.test(e.message)) { log(`${b.id}: #${record.pr} not signed, Kay decides: ${e.message}`); break; }
        // A tester Kay accepted is not a collaborator until the invitation is accepted (F8): Kay decides that one.
        if (/not in the beta cohort/.test(e.message) && (invited ??= new Set(api(`repos/${COHORT_REPO}/invitations?per_page=100`).map((i) => i.invitee?.id))).has(record.userId)) {
          log(`${b.id}: #${record.pr} not signed, Kay decides: ${record.login} has a pending invitation to the beta cohort`);
          break;
        }
        over.push(String(record.pr));
        if (head[record.pr]) ruledOut[`${b.id} ${record.pr}`] = { sha: head[record.pr], at: now(), ...(/not in the beta cohort/.test(e.message) ? { userId: record.userId } : {}) };
        log(`${b.id}: #${record.pr} ruled out: ${e.message}`);
      }
    }
  }
  return signed;
}

/**
 * Add verdicts to the public repo's verdicts file (what X402_VERDICTS_URL serves) through the contents API: the public
 * list plus each of `add` it lacks, and nothing else, so a verdict Kay took out of the public file stays out (money
 * review F1a). The blob sha makes a concurrent change fail instead of being overwritten. Returns whether it wrote.
 */
export function publishVerdicts({ add, repo = REPO, api = ghApi, write = ghWrite, log = console.log }) {
  const cur = api(`repos/${repo}/contents/registry/bounty-verdicts.json?ref=main`);
  const pub = JSON.parse(Buffer.from(cur.content, 'base64').toString('utf8')).verdicts;
  const id = (v) => `${v.bounty} #${v.pr} ${v.sig}`;
  const added = add.filter((v) => !pub.some((p) => id(p) === id(v)));
  if (!added.length) return false;
  write('PUT', `repos/${repo}/contents/registry/bounty-verdicts.json`, { message: `Verdicts: ${added.map((v) => `${v.bounty} to #${v.pr}`).join(', ')} (auto)`,
    content: Buffer.from(verdictsDoc([...pub, ...added])).toString('base64'), sha: cur.sha, branch: 'main' });
  log(`published ${added.map(id).join(', ')} to ${repo}`);
  return true;
}

const verdictsDoc = (verdicts) => `${JSON.stringify({ version: 2, about: 'Checker verdicts signed by Kay after review (scripts/sign-verdict.mjs). The payout agent pays only the policy winner per bounty (rules 3, 8, 10). docs/bounties/PAYOUTS.md',
  verdicts: [...verdicts].sort((a, b) => a.bounty.localeCompare(b.bounty) || Date.parse(a.pushedAt) - Date.parse(b.pushedAt)) }, null, 2)}\n`;

export function writeVerdicts(file, verdicts) {
  writeFileSync(`${file}.tmp`, verdictsDoc(verdicts));
  renameSync(`${file}.tmp`, file);
}

export async function main(argv, { api = ghApi, fetchImpl = fetch } = {}) {
  const { values: f, positionals: pos } = parseArgs({ args: argv, allowPositionals: true, options: {
    key: { type: 'string' }, reviewed: { type: 'string' }, over: { type: 'string', multiple: true }, verdicts: { type: 'string' }, bounties: { type: 'string' }, repo: { type: 'string' }, open: { type: 'boolean' }, 'no-rpc': { type: 'boolean' } } });
  if (pos[0] === 'keygen') { console.log(`checker public key (X402_CHECKER_PUBKEY): ${await keygen(resolve(pos[1]))}`); return 0; }
  if (pos[0] === 'pubkey') { console.log((await loadCheckerKey(resolve(pos[1]))).publicKey); return 0; }
  if (!['pr', 'rehearsal'].includes(pos[0]) || !pos[1] || !f.key || !f.reviewed) {
    console.error('usage: node scripts/sign-verdict.mjs pr <number> --key <key-file> --reviewed <number> | rehearsal <record.json> --key <key-file> --reviewed rehearsal');
    return 1;
  }
  const bounties = JSON.parse(readFileSync(f.bounties ?? join(ROOT, 'registry', 'bounties.json'), 'utf8'));
  const payToCheck = f['no-rpc'] ? async () => ({ ok: true }) : checkPayoutAccount;
  const record = pos[0] === 'pr'
    ? await recordFromGitHub({ pr: pos[1], repo: f.repo ?? REPO, bounties, api, fetchImpl, payToCheck })
    : JSON.parse(readFileSync(pos[1], 'utf8'));
  // A real bounty's record comes from GitHub (pr mode), never from a hand-written file.
  if (pos[0] === 'rehearsal' && !isSelfTest(record?.verdict?.bounty)) throw new Error(`${pos[1]} is not a self-test record (b-rehearsal or b-rehearsal-2 to -99); a bounty is signed with: pr <number>`);
  const file = f.verdicts ?? VERDICTS;
  const existing = existsSync(file) ? JSON.parse(readFileSync(file, 'utf8')).verdicts : [];
  if (pos[0] === 'pr') {
    const earlier = earlierOpen({ record, repo: f.repo ?? REPO, api, existing, over: f.over ?? [], reopened: bounties.bounties.find((b) => b.id === record.bounty)?.reopened ?? null });
    if (earlier.length) throw new Error(`#${earlier.join(', #')} pushed earlier for ${record.bounty}, its audit passed or is still running, and it has no verdict: rule 3 decides it first. Sign it, or rule it out and pass --over <pr>`);
  }
  const key = await loadCheckerKey(resolve(f.key));
  if (f.open) throw new Error('--open is gone: the cohort is read for every pull request, and PUBLIC_OPENS_AT decides per proof whether it applies');
  const cohort = pos[0] === 'pr' ? cohortIds(api) : null;
  const signed = await signRecord({ record, bounties, key, reviewed: f.reviewed, existing, cohort, payToCheck });
  appendVerdict(file, signed);
  const { sig, ...fields } = signed;
  console.log(JSON.stringify(fields, null, 2));
  console.log(`signed by ${key.publicKey}; written to ${file}. Commit it and release it to the public repo so X402_VERDICTS_URL serves it.`);
  return 0;
}

if (import.meta.url === pathToFileURL(process.argv[1] ?? '').href) {
  main(process.argv.slice(2)).then((c) => { process.exitCode = c; }, (e) => { console.error(e.message); process.exitCode = 1; });
}
