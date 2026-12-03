import Statements.Claims
import Routine.BerthHelpers

namespace Proofs

open Berth

/-- Proof of Section 3.6 Assumption 1 (Stale-`q` Overrun Work Bound:
`W_rem + W_new ≤ 2 * (f + k_max)`), parameterized by `Statements.WorkInFlightBound`. -/
theorem staleQOverrunBound (hWork : Statements.WorkInFlightBound) :
    Statements.StaleQOverrunBound := by
  intro p1 p2 f kMax tPrev1 t1 tEnd t2 WRem slot1 trace1 slot2 trace2
    hf hkMax hInit1 hTrace1 _hWRemNonneg hWRemLe hZero2 hTrace2
  have hW1 : totalSharedWork (applySharedTrace slot1 trace1) t1 ≤ f + kMax :=
    hWork p1 f kMax tPrev1 t1 slot1 trace1 hf hkMax hInit1 hTrace1
  have hInit2 : totalSharedWork slot2 tEnd ≤ f + kMax := by
    linarith
  have hW2 : totalSharedWork (applySharedTrace slot2 trace2) t2 ≤ f + kMax :=
    hWork p2 f kMax tEnd t2 slot2 trace2 hf hkMax hInit2 hTrace2
  linarith

end Proofs
