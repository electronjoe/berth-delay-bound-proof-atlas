import Statements.Claims
import Routine.BerthHelpers

namespace Proofs

open Berth

/-- Proof of Section 3.6 Assumption 2 (Multi-Thread Per-Process Work Bound:
`∑ i, W_i ≤ m * (f + k_max)`), parameterized by `Statements.WorkInFlightBound`. -/
theorem multiThreadWorkBound (hWork : Statements.WorkInFlightBound) :
    Statements.MultiThreadWorkBound := by
  intro m f kMax tReq tPrev qInit traces hf hkMax hInit hTraces
  have hPerThread :
      ∀ i : Fin m,
        totalSharedWork (applySharedTrace (SingleThreadSlot (qInit i)) (traces i)) tReq ≤
          f + kMax := by
    intro i
    exact hWork 1 f kMax (tPrev i) tReq (SingleThreadSlot (qInit i)) (traces i)
      hf hkMax (hInit i) (hTraces i)
  have hSum :
      (∑ i : Fin m,
        totalSharedWork (applySharedTrace (SingleThreadSlot (qInit i)) (traces i)) tReq) ≤
        ∑ _i : Fin m, (f + kMax) :=
    Finset.sum_le_sum (fun i _ => hPerThread i)
  simpa [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul] using hSum

end Proofs
