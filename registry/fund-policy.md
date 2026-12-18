# Lean Directory fund policy

Draft 3, 12 Dec 2026 (first published 10 Dec 2026). Every figure on /fund is read from Solana mainnet; this file says what the fund may do with it.

## Where the money comes from

Creator fees from the $LDR token (mint `63SErNtBMa4oM2P2QFFu62YTzuNQCtxwBufH5rLHpump`) are claimed into the fund wallet `9tcoiUim24CRXkuNNziNU8S9pF9oANA2uV5Xs1Lu1vQu`. The fund has no other income and makes no forecast of fees.

## How each claim is split

| Bucket | Share | Pays for |
|---|---|---|
| Proof network | 15% | GPU time for zk proofs of kernel checks, on-chain receipts, review inference |
| Community audit fund | 30% | part of the audit of a listed program going to mainnet, paid to the auditor |
| Validator | 20% | compute for the Lean validator, then a testnet node |
| Proof bounties | 10% | $LDR for bounty rewards and the buy-and-burn that matches each payout |
| Reserve | 25% | untouched; a floor of 30 SOL |

A bucket left unspent for 90 days moves to the reserve. No month spends more than 25% of the balance outside the reserve.

## Proof bounties

1. **The fund picks each bounty**: one property of one listed program at one commit, written as a Lean statement. At most 2 bounties per listing per month, and at most 4 per program per month on the core track: bounties on the math of a Solana program whose own Rust the fund translated into Lean (docs/case-studies in github.com/kaylum54/lean-directory: today SPL Stake Pool and Orca Whirlpools), which count against no listing.
2. **Anyone can claim it** by opening a pull request to github.com/kaylum54/lean-directory that adds `bounties/<id>/Proof.lean` (the exact statement, proved) and `bounties/<id>/PAYOUT.txt` (one Solana wallet address). A pull request without a valid address in that file fails the check, and the fund pays only the address in the winning pull request as of its passing commit. The proof is kernel-checked against the pinned commit, using only Lean's standard axioms (`propext`, `Classical.choice`, `Quot.sound`). No `sorry`, no `native_decide`, no new axioms.
3. **First passing proof wins.** The winner is the pull request whose proof passes the check first, ordered by when its passing commit was pushed. Opening a pull request early reserves nothing.
4. **Rewards are fixed in $LDR.** When a bounty opens, the fund buys its reward in $LDR and holds it for that bounty; the bounty shows the exact amount and the buy transaction. The winner is paid exactly that amount, to the address in the winning pull request, within 24 hours of the pull request being reviewed and found to match, often sooner. If a bounty is withdrawn, its $LDR stays with the fund for a later bounty.
5. **Each payout triggers a buy-and-burn of the same amount**: the fund buys the same number of $LDR as the reward in swaps the fund wallet signs itself, spread over 12 to 24 hours, then burns it.
6. **Every reward buy, payout, buy-and-burn and burn is a row on /fund**, linked to its transactions and to the proof's receipt.
7. The fund may withdraw an open bounty that turns out to be false, trivial or already proven. A bounty that is already being claimed in an open pull request is not withdrawn.
8. **Fair share**: one solver (one GitHub account and one payout address) is paid for at most 3 bounties in any rolling 7 days. A further passing proof from that solver is queued, and paid if no one else passes that bounty within 72 hours.
9. **Batched releases**: new bounties open together, at a time announced on /bounties, so everyone sees them at once.
10. **Account age**: outside the beta period, a pull request from a GitHub account less than 30 days old is not eligible for payment. While the beta runs, only members of the hand-vetted beta cohort are paid, whatever the age of their account.
11. **Authors are not paid for their own repository**: the GitHub account that owns a bounty's target repository is not paid for that bounty. Its passing proof never blocks the earliest eligible one.

## What the fund never does

- Pay anyone for promoting $LDR, or promise holders any return.
- Sell the $LDR it bought.
- Spend without a ledger entry: the ledger script fails if any outgoing transaction has no recorded spend.
- Pay its own team bounties.

## Dated decisions

- **17 Dec 2026, exception to rule 2 for named `native_decide` lemmas.** A bounty may name modules of its pinned target whose `native_decide` lemmas it trusts (`trusted_native_modules` in its entry). For such a bounty, the proof may also rest on the axioms `native_decide` adds (on the pinned toolchain, one per use, named `<lemma>._native.native_decide.ax_<n>`, in place of `Lean.ofReduceBool`), and only on those declared in the named modules at the bounty's pinned commit. `Proof.lean` itself still may not contain `native_decide`, `ofReduceBool`, `decide +native`, `bv_decide` or any other construct the checker forbids. Each such bounty's page says it trusts Lean's compiler for those lemmas. Kay's decision. It applies when published, under the beta-period rule below.
- **15 Dec 2026, amendment to rule 5.** The last sentence of the 12 Dec 2026 amendment ("each verdict is still reviewed and signed by hand before the agent pays it") is replaced: each verdict is signed with the fund's checker key, by Kay or by the fund's automatic signer. The automatic signer signs a pull request only when the trusted gate and audit jobs passed on its head commit, every pull request pushed earlier on the same bounty is decided (rule 3), and the solver is eligible (rules 10 and 11, and the beta cohort); any other case is left for Kay to review and sign by hand. Each signed verdict is published in registry/bounty-verdicts.json, and the payout agent pays it no sooner than 60 minutes after it first sees it, during which the fund can withdraw the verdict or pause payouts. The fund wallet still signs each opening. It applies when published, under the beta-period rule below.
- **15 Dec 2026.** Rule 1: fund-tools bounties, on the open-source tools the fund's own payouts run through (today Lean Guard and the bounty escrow), have their own cap of 2 per tool per month and count against no listing. Rule 11 applies: the tool's author is never paid for them. It applies when published, under the beta-period rule below.
- **12 Dec 2026, amendment to rule 5.** Rule 5 becomes: "5. **Each payout is matched by a burn of the same amount, bought when the bounty opens**: before a bounty opens, the fund buys twice its reward in $LDR, in swaps the fund wallet signs itself spread over 12 to 24 hours. Half is the reward (rule 4). The other half goes into the bounty's own burn account, which can never be closed or reused, and the fund's payout key is approved to burn or move exactly that amount from it. After the payout, the fund's payout agent burns the amount paid from that account, with a memo naming the bounty and the winning proof, within 24 hours of the payout. That burn transaction is the record that the burn is done. If the bounty is withdrawn, the fund wallet takes its burn account's $LDR back, like its reward." Bounties opened before this amendment keep the old rule 5. The fund wallet still signs each opening, and each verdict is still reviewed and signed by hand before the agent pays it.
- **12 Dec 2026.** Rule 1: core-track bounties, on the fund's own Lean translations of Solana programs' math, have their own cap of 4 per program per month and count against no listing. It applies when published, under the beta-period rule below.
- **12 Dec 2026.** Beta period: from 12 Dec 2026 until the public bounty program opens, a policy change applies when it is published here and on /fund, not 7 days later, and every change is listed here with its date. The opening of the public program will be announced on /fund at least 7 days ahead, and the 7-day notice applies again from then. The changes of 11 and 12 Dec 2026 (rule 11, rule 5's swaps, operational self-tests and this beta-period rule) each applied on the day it was published, although the policy then in force asked for 7 days' notice.
- **18 Dec 2026, rule 5 for the opening batch.** For the bounties that open with the public program on 18 Dec 2026 (b-035 to b-036 and the new bounties opened with them), the fund's buys need not be spread over 12 to 24 hours: each bounty's buy is at least 4 swaps the fund wallet signs itself, with no minimum time between them. Everything else in rule 5 is unchanged. Kay's decision; it applies when published, under the beta-period rule below.
- **18 Dec 2026.** The public bounty program opens at 10:00 UTC on 18 Dec 2026 (2026-12-18T10:00:00Z). A proof whose passing commit is pushed before then is paid only to a beta cohort member; one pushed at or after it is open to everyone, under rule 10. Kay's decision.
- **17 Dec 2026.** The public bounty program opens when its opening is published here and on /fund, without the 7 days' notice the 12 Dec 2026 decision announced. Kay's decision. The 7-day notice for later policy changes applies from the opening.
- **12 Dec 2026.** Rule 10 (account age) applies from the opening of the public bounty program. Until then, membership of the hand-vetted beta cohort is the eligibility gate: only cohort members are paid, and their account age is not checked. It applies when published, under the beta-period rule above.
- **12 Dec 2026.** Bounties b-001 and b-003 to b-006, listed on 10 Dec 2026 before the beta and never funded, are paused until the beta ends. They show as opening next, and no reward is bought for them meanwhile. Pull requests already open on them stay open and are judged in push order when they reopen, under the policy then in force.
- **12 Dec 2026.** Operational self-tests of the payout rail are not bounties. Each pays at most 1 $LDR to a wallet the fund controls, is labelled rehearsal on /fund, and gets the same matching buy-and-burn as a bounty payout.
- **11 Dec 2026.** Rule 11: the owner of a bounty's target repository is not paid for that bounty.
- **11 Dec 2026.** Rule 5's buys are swaps the fund wallet signs itself (several over 12 to 24 hours), not a recurring order, so every buy shows on the public ledger as the fund wallet paying and receiving $LDR in one transaction.
- **10 Dec 2026.** Beta first: the first batch of bounties is worked by an approved beta cohort, applied for with the form at lean.directory/bounties#beta; the bounties open to everyone on a date announced on /fund.

## Changes

Outside the beta period, this policy changes only by a new dated version on /fund, at least 7 days before it applies. During the beta period (from 12 Dec 2026 until the public bounty program opens), a change applies when it is published here and on /fund, and each change is listed under Dated decisions with its date.
