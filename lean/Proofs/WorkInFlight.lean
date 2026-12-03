import Statements.Claims
import Routine.BerthHelpers

namespace Proofs

open Berth

/-- Monotonicity of total shared work as time advances without new launches. -/
private lemma totalSharedWork_antitone {p : ℕ} (slot : Fin p → ℝ) {t₁ t₂ : ℝ} (h : t₁ ≤ t₂) :
    totalSharedWork slot t₂ ≤ totalSharedWork slot t₁ := by
  unfold totalSharedWork queuedWork
  exact Finset.sum_le_sum (fun i _ => Routine.max_zero_sub_antitone h)

/-- Admitting one launch `sl` with `0 ≤ sl.ev.duration` increases total shared
work at `sl.ev.launchTime` by exactly `sl.ev.duration`. -/
private lemma totalSharedWork_updateSlot {p : ℕ} (slot : Fin p → ℝ) (sl : SharedLaunch p)
    (hd : 0 ≤ sl.ev.duration) :
    totalSharedWork (updateSlot slot sl) sl.ev.launchTime =
      totalSharedWork slot sl.ev.launchTime + sl.ev.duration := by
  unfold totalSharedWork updateSlot queuedWork nextQueueEnd
  exact Routine.sum_update_max_zero slot sl.proc hd

/-- Proof of Section 3.6 Work-in-Flight Bound (`W ≤ f + k_max`) by induction on
the time-ordered shared-budget feed-control trace. -/
theorem workInFlightBound : Statements.WorkInFlightBound := by
  intro p f kMax tPrev tReq slot trace hf hkMax hInit hTrace
  induction hTrace with
  | nil hTime =>
    exact le_trans (totalSharedWork_antitone _ hTime) hInit
  | @cons tPrev slot sl rest hMono hBeforeReq hDurNonneg hDurLe hQueueBound hTail ih =>
    apply ih
    rw [totalSharedWork_updateSlot slot sl hDurNonneg]
    linarith

end Proofs
