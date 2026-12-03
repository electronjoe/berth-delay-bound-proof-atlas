import Statements.Claims
import Routine.BerthHelpers

namespace Proofs

open Berth

/-- Proof of Section 3.6 Engine-Step Slack-Rule Delay and SLO Bound,
parameterized by the upstream Work-in-Flight Bound (`Statements.WorkInFlightBound`). -/
theorem engineStepDelayBound (hWork : Statements.WorkInFlightBound) :
    Statements.EngineStepDelayBound := by
  intro p f kMax sD cS c b D r rActual g tPrev tClose slot trace turns
    hf hkMax hsD hcS hInit hTrace _hSlack hCloseLe hSched
  have hW : totalSharedWork (applySharedTrace slot trace) tClose ≤ f + kMax :=
    hWork p f kMax tPrev tClose slot trace hf hkMax hInit hTrace
  have hSplit :
      totalDelay turns =
        (turns.map ContextTurn.beWork).sum + (turns.map ContextTurn.switchCost).sum := by
    unfold totalDelay
    exact Routine.list_sum_map_add turns ContextTurn.beWork ContextTurn.switchCost
  have hWorkLeW : (turns.map ContextTurn.beWork).sum ≤ f + kMax :=
    le_trans hSched.total_work_le hW
  have hWorkLeSlice : (turns.map ContextTurn.beWork).sum ≤ (turns.length : ℝ) * sD :=
    Routine.list_sum_map_le_length_mul turns ContextTurn.beWork sD hSched.work_le_slice
  have hWorkLeMin :
      (turns.map ContextTurn.beWork).sum ≤ min (f + kMax) ((turns.length : ℝ) * sD) :=
    le_min hWorkLeW hWorkLeSlice
  have hSwitchLe : (turns.map ContextTurn.switchCost).sum ≤ (turns.length : ℝ) * cS :=
    Routine.list_sum_map_le_length_mul turns ContextTurn.switchCost cS hSched.switch_le_cost
  have hDelay :
      totalDelay turns ≤ min (f + kMax) ((turns.length : ℝ) * sD) + (turns.length : ℝ) * cS := by
    linarith
  refine ⟨hDelay, ?_⟩
  intro hFitsGuard hPred
  unfold needBy at hCloseLe
  linarith

end Proofs
