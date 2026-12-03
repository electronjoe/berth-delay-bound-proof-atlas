import Statements.Claims
import Routine.BerthHelpers

namespace Proofs

open Berth

/-- Helper: given any `ValidTurnSchedule s cS W turns` with `W ≤ f + kMax`,
the total delay across `turns` is bounded by
`min (f + kMax) (turns.length * s) + turns.length * cS`. -/
private lemma turnSchedule_delay_le {f kMax s cS W : ℝ} {turns : List ContextTurn}
    (hW : W ≤ f + kMax)
    (hSched : ValidTurnSchedule s cS W turns) :
    totalDelay turns ≤ min (f + kMax) ((turns.length : ℝ) * s) + (turns.length : ℝ) * cS := by
  have hSplit :
      totalDelay turns =
        (turns.map ContextTurn.beWork).sum + (turns.map ContextTurn.switchCost).sum := by
    unfold totalDelay
    exact Routine.list_sum_map_add turns ContextTurn.beWork ContextTurn.switchCost
  have hWorkLeW : (turns.map ContextTurn.beWork).sum ≤ f + kMax :=
    le_trans hSched.total_work_le hW
  have hWorkLeSlice : (turns.map ContextTurn.beWork).sum ≤ (turns.length : ℝ) * s :=
    Routine.list_sum_map_le_length_mul turns ContextTurn.beWork s hSched.work_le_slice
  have hWorkLeMin : (turns.map ContextTurn.beWork).sum ≤ min (f + kMax) ((turns.length : ℝ) * s) :=
    le_min hWorkLeW hWorkLeSlice
  have hSwitchLe : (turns.map ContextTurn.switchCost).sum ≤ (turns.length : ℝ) * cS :=
    Routine.list_sum_map_le_length_mul turns ContextTurn.switchCost cS hSched.switch_le_cost
  linarith

/-- Proof of Section 3.6 Arrival-Deadline Request Delay Bound, parameterized by
the upstream Work-in-Flight Bound (`Statements.WorkInFlightBound`). -/
theorem requestDelayBound (hWork : Statements.WorkInFlightBound) : Statements.RequestDelayBound := by
  intro p f kMax s cS tPrev tReq slot trace turns hf hkMax hs hcS hInit hTrace hSched
  have hW : totalSharedWork (applySharedTrace slot trace) tReq ≤ f + kMax :=
    hWork p f kMax tPrev tReq slot trace hf hkMax hInit hTrace
  have hMain := turnSchedule_delay_le hW hSched
  refine ⟨hMain, ?_⟩
  intro hSat
  have hMin : min (f + kMax) ((turns.length : ℝ) * s) = (turns.length : ℝ) * s :=
    min_eq_right hSat
  linarith

end Proofs
