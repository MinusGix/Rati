/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchSlopes
import Rati.Condensation.ParityEnvelope

/-!
# What rounding the marks down costs

Approach the affordable pair from below. Each singleton is then
controlled without any upper bound on the slope of binary entropy
at zero. The same estimate works on both sides of the crossing.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

variable {x y : ℝ} {n : Noise}

/-- The coordinates are nonnegative and no larger than the marks
found by spending both singleton budgets in full. -/
structure Below (n : Noise) (x y : ℝ) : Prop where
  fst : x ∈ Icc 0 (first n)
  snd : y ∈ Icc 0 (other n)

namespace Below
variable (h : Below n x y)
include h

theorem x_mem : x ∈ domain := ⟨h.fst.1,h.fst.2.trans (first_mem n).2⟩

theorem y_mem : y ∈ domain := ⟨h.snd.1,h.snd.2.trans (other_mem n).2⟩

/-- Pay at most 0.3 nats per unit of missing mark probability.
The bound is uniform in the noise. -/
theorem loss :
    upperEnd n x y ≤ optimum n + 0.3 * ((first n - x) + (other n - y)) := by
  obtain ⟨a,b,c⟩ := equal n
  have dx := h.fst.2
  have dy := h.snd.2
  have hx := first_mem n
  have hy := other_mem n
  rw [upperEnd,cost,min_max_distrib_left]
  apply max_le
  · refine (min_le_right _ _).trans (max_le ?_ ?_)
    · linarith only [lost n hy dx,left_step n h.x_mem h.y_mem hy dy,b,dx,dy]
    linarith only [side_step n h.x_mem hx dx,a,dx,dy]
  have d := drop n h.y_mem hy hx dy
  rw [capped_swap n y,capped_swap n (other n)] at d
  change capped n x y ≤ _
  linarith only [drop n h.x_mem hx h.y_mem dx,d,c]

theorem bracket : optimum n ≤ upperEnd n x y :=
  (trial_bracket n (unit h.x_mem) (unit h.y_mem)).2

end Below

end Rati.Condensation.NoisyParity.Masks.Priority.Search
