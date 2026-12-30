import Rati.Bridge.AcquisitionFeedback

/-!
# When observing both routes helps, and when it hurts

One source gives Buy utility one and Pass utility zero. Give the old
prediction of zero weight one. The paired update then predicts one half.
A single random observation predicts one or zero with equal probability.
-/

namespace AcquisitionFeedbackExamples

open Rati.Bridge.AcquisitionFeedback

def source : List Trial := [⟨1, 0, 0⟩]

/-- The bound of one half is attained. The same update suffers the
opposite loss when the new target favors Pass. -/
theorem either_direction :
    let paired := takeBuy (total source)
    let single := avg source 0 takeBuy
    paired - single = 1/2 ∧ paired * (-1) - single * (-1) = -1/2 := by
  decide +kernel

/-- A smaller squared error is compatible with worse decisions under
shift. The paired forecast is closer to -1, yet always buys. -/
theorem lower_error :
    (total source / 2 - (-1))^2 = (9/4 : ℚ) ∧
    avg source 0 (fun z => (z / 2 - (-1))^2) = 5/2 ∧
    (9/4 : ℚ) < 5/2 := by
  decide +kernel

/-- Observing both can also leave a tie. The single observation buys
half the time in this example. -/
theorem paired_tie :
    let xs : List Trial := [⟨1, 1, 0⟩]
    takeBuy (total xs) = 0 ∧ avg xs 0 takeBuy = 1/2 := by
  decide +kernel

/-- With two identical trials and prior numerator one, buying on the next
target loses one. Each extra route costs 3/10. A nonempty precommitted
audit cannot pay, even at the upper bound. If we pair exactly the Buy
assignments, their contributions become zero, leaving -2 for each Pass.
The probability of buying is then 1/4 at expected expense 3/10. -/
theorem observe_before_auditing :
    let xs : List Trial := [⟨1, 1, 0⟩, ⟨1, 1, 0⟩]
    let p := avg xs 1 takeBuy
    let fee : ℚ := 3/10
    let conditional := (takeBuy 1 + 2 * takeBuy (-1) + takeBuy (-3)) / 4
    p = 3/4 ∧ auditCeiling (1 + total xs) p (-1) < fee ∧
      conditional < 1/2 ∧ conditional * (-1) - (0 + fee + fee + 2 * fee) / 4 > p * (-1) := by
  decide +kernel

end AcquisitionFeedbackExamples
