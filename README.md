# Berth GPU Scheduling Delay Bounds — Proof Atlas

[![Verify Lean claims](https://github.com/electronjoe/berth-delay-bound-proof-atlas/actions/workflows/verify-lean.yml/badge.svg)](https://github.com/electronjoe/berth-delay-bound-proof-atlas/actions/workflows/verify-lean.yml)
[![Publish Proof Atlas](https://github.com/electronjoe/berth-delay-bound-proof-atlas/actions/workflows/github-pages.yml/badge.svg)](https://github.com/electronjoe/berth-delay-bound-proof-atlas/actions/workflows/github-pages.yml)

Source-linked Lean 4 **Proof Atlas** formalizing Section 3.6 (*The delay a request can see*) of:

> Mohammadali Khodabandehlou, Mahdi Alizadeh, Lei Gao, Murali Annavaram, Bhaskar Krishnamachari,
> *Berth: SLO-Preserving GPU Sharing Without New Preemption*,
> [arXiv:2611.25091v1](https://arxiv.org/abs/2611.25091v1) (November 2026).

- **Live Proof Atlas (Explorer & Dashboard):** https://electronjoe.github.io/berth-delay-bound-proof-atlas/
- **Progress Dashboard:** https://electronjoe.github.io/berth-delay-bound-proof-atlas/progress.html
- **Verification Manifest:** generated at `dist/VERIFICATION.md` on every build and published to GitHub Pages.

## Verification Manifest Summary

- **Resolution profile:** `quick` triage mode (`proof_work.mode = "paper"`, `witness_search = "skip"`, undistilled exploratory proofs).
- **Lean toolchain & dependencies:** `leanprover/lean4:v4.33.1`, Mathlib pinned at `v4.33.1` (zero third-party packages), standard classical axioms (`Classical.choice`, `Quot.sound`, `propext`), **0 statement default-value hazards**, **0 `noncomputable` statement constants**.
- **CI verification tier:** `paranoid` (offline network-isolated `unshare` namespace, hash-locked `Challenge.lean` / `Solution.lean`, built-in `leanchecker --fresh` replay).
- **Headline claims (3/3 unconditionally closed in Lean; all flagged *Needs author confirmation* in `quick` mode):**
  1. `claim:work-in-flight` (`Statements.WorkInFlightBound` / `Assembly.workInFlightBound`): $W \le f + k_{\max}$ for any $p$-process shared-budget feed-control trace.
  2. `claim:request-delay` (`Statements.RequestDelayBound` / `Assembly.requestDelayBound`): arrival-deadline request delay $\le \min(f + k_{\max}, n s) + n c_s$ and $k_{\max}$-independent saturation once $n s \le f + k_{\max}$.
  3. `claim:engine-step-delay` (`Statements.EngineStepDelayBound` / `Assembly.engineStepDelayBound`): post-slack-close engine-step delay $\le \min(f + k_{\max}, n s_d) + n c_s$ and target deadline satisfaction $t_{\text{finish}} \le b + D$ when delay fits in guard $g$ and $r_{\text{actual}} \le r$.
- **Supporting claims (2/2 unconditionally closed in Lean; flagged *Needs author confirmation* in `quick` mode):**
  4. `claim:stale-q-bound` (`Statements.StaleQOverrunBound` / `Assembly.staleQOverrunBound`): Assumption 1 single-overrun stale-$q$ work bound $W_{\text{rem}} + W_{\text{new}} \le 2(f + k_{\max})$.
  5. `claim:multithread-bound` (`Statements.MultiThreadWorkBound` / `Assembly.multiThreadWorkBound`): Assumption 2 multi-thread per-process work bound $\sum_{i=1}^m W_i \le m(f + k_{\max})$.

## Documented Scope Caveats & Proposed Manuscript Clarifications

Blind 3-agent correspondence checks (`comparisons.json`, with `manuscript-edits.json` suggestions) surfaced two notable mathematical clarifications in Section 3.6 plus explicit abstract-scheduler modeling choices:

1. **Engine-step delay bound (`claim:engine-step-delay`, §3.6 lines 140–143):** While slack is open ($t + f + c < \mathit{need\_by}$), Berth admits multiple best-effort batches, so *cumulative* delay from step start $b$ can exceed $\min(f + k_{\max}, n s_d) + n c_s$. The bound holds specifically for **post-slack-close** delay (from $t_{\text{close}} \le \mathit{need\_by}$), which suffices for the deadline guarantee $t_{\text{finish}} \le b + D$. In Lean, `SlackAdmitted` is retained in the statement while $t_{\text{close}} \le \mathit{need\_by}$ is assumed directly.
2. **Stale-$q$ overrun bound (`claim:stale-q-bound`, §3.6 lines 146–149):** The $2(f + k_{\max})$ bound holds for a **single** overrun cycle ("the next request") before a best-effort device synchronization resets $q$; $k$ consecutive overruns without an intervening best-effort sync can accumulate up to $(k + 1)(f + k_{\max})$.
3. **Abstract scheduler assumptions:** Serialized atomic multi-process shared-memory slot updates, additive `ValidTurnSchedule` delay, uniform slice $s$ across all $n$ turns, single-process multi-thread scope without cross-thread $q$-staleness, and skipped `--witness` examples (`quick` triage mode).

## Local Reproduction

```bash
# 1. Build Statements, Routine, Proofs, Assembly, Challenge, and Solution
cd lean
lake exe cache get
lake build

# 2. Replay the independent kernel checker on the hash-locked Solution harness
lake env leanchecker --fresh Solution

# 3. Verify hash-locked Challenge/Solution and rebuild the static Proof Atlas & manifest
cd ..
python3 tools/proof-atlas/scripts/atlas.py challenge . --check
python3 tools/proof-atlas/scripts/atlas.py build .
python3 tools/proof-atlas/scripts/atlas.py manifest .
```

## AI-Use & Model Provenance Disclosure

This Proof Atlas repository—including the abstract Lean 4 model in `lean/Statements/`, helper lemmas in `lean/Routine/`, proofs in `lean/Proofs/`, structured Lamport explanations in `lamport/`, and blind 3-agent correspondence comparisons in `comparisons.json`—was authored using an AI coding agent (**Antigravity** running **Gemini**) following the `build-proof-atlas` skill workflow. All formal theorem claims are machine-checked by the Lean 4 kernel (`v4.33.1`) and independently replayed by `leanchecker --fresh` in offline `paranoid` GitHub Actions CI; prose explanations and correspondence analyses are not machine-checked and remain marked *Needs author confirmation* until reviewed by the paper's authors.
