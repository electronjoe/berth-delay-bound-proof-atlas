import Statements.BerthModel

namespace Statements

open Berth

/-- **Section 3.6 (Work-in-Flight Bound):**
Starting from an initial GPU state with at most `f + kMax` best-effort work
queued (for example, an idle GPU with `0` queued work), under feed control
(shared queue budget `f`, maximum kernel duration `kMax`, and request gate
blocking launches after `tReq`), when a request launches its first kernel at
`tReq`, the total best-effort work `W` on the GPU satisfies `W ≤ f + kMax`. -/
def WorkInFlightBound : Prop :=
  ∀ (p : ℕ) (f kMax tPrev tReq : ℝ) (slot : Fin p → ℝ) (trace : List (SharedLaunch p)),
    0 ≤ f →
    0 ≤ kMax →
    totalSharedWork slot tPrev ≤ f + kMax →
    ValidSharedFeedTrace f kMax tReq tPrev slot trace →
    totalSharedWork (applySharedTrace slot trace) tReq ≤ f + kMax

/-- **Section 3.6 (Arrival-Deadline Request Delay Bound):**
When a latency-critical request launches at `tReq` after a valid feed-control
trace (from an initial state with at most `f + kMax` best-effort work) and
encounters `n = turns.length` best-effort context turns of slice at most `s`
and switch cost at most `cS` (with the request gate admitting nothing new),
the request finishes at most `min (f + kMax) (n * s) + n * cS` later than
alone. Moreover, once `n * s ≤ f + kMax`, the bound saturates at `n * s + n * cS`
independently of `kMax`. -/
def RequestDelayBound : Prop :=
  ∀ (p : ℕ) (f kMax s cS tPrev tReq : ℝ)
    (slot : Fin p → ℝ) (trace : List (SharedLaunch p)) (turns : List ContextTurn),
    0 ≤ f →
    0 ≤ kMax →
    0 ≤ s →
    0 ≤ cS →
    totalSharedWork slot tPrev ≤ f + kMax →
    ValidSharedFeedTrace f kMax tReq tPrev slot trace →
    ValidTurnSchedule s cS (totalSharedWork (applySharedTrace slot trace) tReq) turns →
    totalDelay turns ≤ min (f + kMax) ((turns.length : ℝ) * s) + (turns.length : ℝ) * cS ∧
    ((turns.length : ℝ) * s ≤ f + kMax →
      totalDelay turns ≤ (turns.length : ℝ) * s + (turns.length : ℝ) * cS)

/-- **Section 3.6 (Engine-Step Slack-Rule Delay and SLO Bound):**
For an engine step starting at `b` with per-step deadline `D`, predicted
remaining work `r`, guard `g`, switch allowance `c`, and default slice `sD`:
if best-effort launches obey feed control (from an initial state with at most
`f + kMax` queued work) and the slack rule `t + f + c < needBy b D r g` up to
slack-close time `tClose ≤ needBy b D r g` (with no launches admitted after
`tClose`), then over `n = turns.length` post-close best-effort turns:
1. the post-close delay is at most `min (f + kMax) (n * sD) + n * cS`;
2. if that delay fits in the guard (`min (f + kMax) (n * sD) + n * cS ≤ g`)
   and the observed step time predicts the actual remaining step work
   (`rActual ≤ r`), then the step completes by its target deadline `b + D`. -/
def EngineStepDelayBound : Prop :=
  ∀ (p : ℕ) (f kMax sD cS c b D r rActual g tPrev tClose : ℝ)
    (slot : Fin p → ℝ) (trace : List (SharedLaunch p)) (turns : List ContextTurn),
    0 ≤ f →
    0 ≤ kMax →
    0 ≤ sD →
    0 ≤ cS →
    totalSharedWork slot tPrev ≤ f + kMax →
    ValidSharedFeedTrace f kMax tClose tPrev slot trace →
    SlackAdmitted f c (needBy b D r g) trace →
    tClose ≤ needBy b D r g →
    ValidTurnSchedule sD cS (totalSharedWork (applySharedTrace slot trace) tClose) turns →
    totalDelay turns ≤ min (f + kMax) ((turns.length : ℝ) * sD) + (turns.length : ℝ) * cS ∧
    (min (f + kMax) ((turns.length : ℝ) * sD) + (turns.length : ℝ) * cS ≤ g →
      rActual ≤ r →
      tClose + rActual + totalDelay turns ≤ b + D)

/-- **Section 3.6 (Assumption 1: Stale-`q` Overrun Work Bound):**
Suppose before request 1 arrives at `t1`, a valid feed-control trace (from an
initial state with at most `f + kMax` queued work) leaves best-effort work `W1`
on the GPU. If request 1 holds the GPU until `tEnd` so that the tracker `q`
passes while unexecuted work `WRem ≤ W1` still waits on the GPU (without a
synchronization resetting `q`), and a subsequent valid feed-control trace from
the lapsed tracker (`totalSharedWork slot2 tEnd = 0`) runs until request 2
arrives at `t2`, then the total best-effort work request 2 can meet is at most
`2 * (f + kMax)`. -/
def StaleQOverrunBound : Prop :=
  ∀ (p1 p2 : ℕ) (f kMax tPrev1 t1 tEnd t2 WRem : ℝ)
    (slot1 : Fin p1 → ℝ) (trace1 : List (SharedLaunch p1))
    (slot2 : Fin p2 → ℝ) (trace2 : List (SharedLaunch p2)),
    0 ≤ f →
    0 ≤ kMax →
    totalSharedWork slot1 tPrev1 ≤ f + kMax →
    ValidSharedFeedTrace f kMax t1 tPrev1 slot1 trace1 →
    0 ≤ WRem →
    WRem ≤ totalSharedWork (applySharedTrace slot1 trace1) t1 →
    totalSharedWork slot2 tEnd = 0 →
    ValidSharedFeedTrace f kMax t2 tEnd slot2 trace2 →
    WRem + totalSharedWork (applySharedTrace slot2 trace2) t2 ≤ 2 * (f + kMax)

/-- **Section 3.6 (Assumption 2: Multi-Thread Per-Process Work Bound):**
If one best-effort process has `m` launching threads, each independently
maintaining its own per-thread queue tracker under feed control (starting from
at most `f + kMax` queued work per thread) with budget `f` and maximum kernel
duration `kMax` up to request arrival `tReq`, then the total best-effort work
in flight across all `m` threads is at most `m * (f + kMax)`. -/
def MultiThreadWorkBound : Prop :=
  ∀ (m : ℕ) (f kMax tReq : ℝ)
    (tPrev : Fin m → ℝ) (qInit : Fin m → ℝ) (traces : Fin m → List (SharedLaunch 1)),
    0 ≤ f →
    0 ≤ kMax →
    (∀ i : Fin m, totalSharedWork (SingleThreadSlot (qInit i)) (tPrev i) ≤ f + kMax) →
    (∀ i : Fin m,
      ValidSharedFeedTrace f kMax tReq (tPrev i) (SingleThreadSlot (qInit i)) (traces i)) →
    (∑ i : Fin m,
      totalSharedWork (applySharedTrace (SingleThreadSlot (qInit i)) (traces i)) tReq) ≤
      (m : ℝ) * (f + kMax)

end Statements
