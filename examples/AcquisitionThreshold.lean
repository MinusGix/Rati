import Rati.Bridge.AcquisitionThreshold

/-! Two prices at which a gain forecast can be misleading. -/

open Rati.Bridge.AcquisitionThreshold

namespace AcquisitionThreshold

/-- A forecast at the purchase threshold passes. Here it has smaller
all-price regret than the alternative, but loses the profitable purchase. -/
theorem reversal :
    signedArea 0 1 < signedArea 3 1 ∧ regret 3 1 0 < regret 0 1 0 := by
  decide +kernel

/-- With a strictly negative target, forecasting zero avoids every
nonnegative-price mistake and can still have positive all-price area. -/
theorem subsidy :
    surchargeArea 0 (-2) = 0 ∧ signedArea 0 (-2) = 2 := by
  decide +kernel

end AcquisitionThreshold
