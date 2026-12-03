import Prelude

namespace Berth

/-- A best-effort kernel launch event at wall-clock time `launchTime` with
predicted (and under Assumption 1, actual) GPU duration `duration`. -/
structure Launch where
  launchTime : ℝ
  duration : ℝ

/-- Predicted completion timestamp `q` after admitting a kernel launch into a
FIFO queue tracker: `q' = max(t, q) + d` (§3.2). -/
def nextQueueEnd (q : ℝ) (ev : Launch) : ℝ :=
  max ev.launchTime q + ev.duration

/-- Remaining queued (including currently running) best-effort work at time `t`
represented by predicted completion timestamp `q`: `max(0, q - t)`. -/
def queuedWork (q t : ℝ) : ℝ :=
  max 0 (q - t)

/-- A launch event in a `p`-process shared-budget system identifying which
best-effort process `proc` issues kernel `ev`. -/
structure SharedLaunch (p : ℕ) where
  proc : Fin p
  ev : Launch

/-- Total outstanding best-effort work across `p` processes sharing a GPU at
time `t`, computed from their published shared-memory timestamps `slot`. -/
def totalSharedWork {p : ℕ} (slot : Fin p → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin p, queuedWork (slot i) t

/-- Update process `i`'s shared-memory completion timestamp upon admitting
kernel `ev` while leaving all sibling processes' slots unchanged. -/
def updateSlot {p : ℕ} (slot : Fin p → ℝ) (sl : SharedLaunch p) : Fin p → ℝ :=
  fun j => if j = sl.proc then nextQueueEnd (slot sl.proc) sl.ev else slot j

/-- Final shared-memory slot table after applying a sequence of launches. -/
def applySharedTrace {p : ℕ} (slot : Fin p → ℝ) : List (SharedLaunch p) → (Fin p → ℝ)
  | [] => slot
  | sl :: rest => applySharedTrace (updateSlot slot sl) rest

/-- Inductive validity of a time-ordered best-effort launch trace under Berth's
feed-control queue bound (§3.2) and request gate before arrival time `tReq`:
1. Every kernel has `0 ≤ duration ≤ kMax`.
2. Launches are time-ordered (`tPrev ≤ sl.ev.launchTime ≤ tReq`), modeling the
   request gate admitting no launches after `tReq` while the request runs.
3. Each launch is admitted only when total outstanding best-effort work across
   all `p` processes does not exceed the shared queue budget `f`. -/
inductive ValidSharedFeedTrace {p : ℕ} (f kMax tReq : ℝ) :
    ℝ → (Fin p → ℝ) → List (SharedLaunch p) → Prop where
  | nil {tPrev : ℝ} {slot : Fin p → ℝ}
      (hTime : tPrev ≤ tReq) :
      ValidSharedFeedTrace f kMax tReq tPrev slot []
  | cons {tPrev : ℝ} {slot : Fin p → ℝ} {sl : SharedLaunch p} {rest : List (SharedLaunch p)}
      (hMono : tPrev ≤ sl.ev.launchTime)
      (hBeforeReq : sl.ev.launchTime ≤ tReq)
      (hDurNonneg : 0 ≤ sl.ev.duration)
      (hDurLe : sl.ev.duration ≤ kMax)
      (hQueueBound : totalSharedWork slot sl.ev.launchTime ≤ f)
      (hTail : ValidSharedFeedTrace f kMax tReq sl.ev.launchTime (updateSlot slot sl) rest) :
      ValidSharedFeedTrace f kMax tReq tPrev slot (sl :: rest)

/-- A single GPU context turn given to the best-effort context while a
latency-critical request or engine step is in flight (§3.6). -/
structure ContextTurn where
  beWork : ℝ
  switchCost : ℝ

/-- Validity of a sequence of `n = turns.length` best-effort GPU context turns
competing with a request when at most `W` best-effort work is on the GPU and
the request gate admits nothing new:
- each turn runs at most one time slice `s` (`0 ≤ beWork ≤ s`),
- each turn incurs at most `cS` context-switch overhead (`0 ≤ switchCost ≤ cS`),
- total best-effort work executed across all turns cannot exceed `W`. -/
structure ValidTurnSchedule (s cS W : ℝ) (turns : List ContextTurn) : Prop where
  work_nonneg : ∀ τ ∈ turns, 0 ≤ τ.beWork
  work_le_slice : ∀ τ ∈ turns, τ.beWork ≤ s
  switch_nonneg : ∀ τ ∈ turns, 0 ≤ τ.switchCost
  switch_le_cost : ∀ τ ∈ turns, τ.switchCost ≤ cS
  total_work_le : (turns.map ContextTurn.beWork).sum ≤ W

/-- Total scheduling delay experienced by a request or engine step across a
sequence of best-effort context turns (best-effort execution plus switch cost). -/
def totalDelay (turns : List ContextTurn) : ℝ :=
  (turns.map (fun τ => τ.beWork + τ.switchCost)).sum

/-- Engine-step `need_by` deadline reference (§3.3): `need_by = b + D - r - g`,
where `b` is the step start, `D` the per-step deadline, `r` remaining work,
and `g` the guard. -/
def needBy (b D r g : ℝ) : ℝ :=
  b + D - r - g

/-- Slack-rule admission condition (§3.3 & §3.6): every admitted launch in the
trace occurs strictly before slack closes (`t + f + c < need_by`). -/
def SlackAdmitted {p : ℕ} (f c needByTime : ℝ) (trace : List (SharedLaunch p)) : Prop :=
  ∀ sl ∈ trace, sl.ev.launchTime + f + c < needByTime

/-- Convenience specialization of a valid feed-control trace to a single
launching thread (`p = 1`). -/
def SingleThreadSlot (q : ℝ) : Fin 1 → ℝ :=
  fun _ => q

end Berth
