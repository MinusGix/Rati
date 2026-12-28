/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchError
import Rati.Condensation.ParitySearchLoss

/-!
# Choose a real record by comparing rational costs

Round each of its three prices with certified logarithms, then take
the maximum. A numerical tie goes to the two-label gate.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

/-- Worst excess of the priority record at the working precision. -/
def Prices.priority (c : Prices) := max (max c.other c.first) c.joint
def Prices.useGate (c : Prices) := decide (c.gate ≤ c.priority)
def Prices.best (c : Prices) := min c.gate c.priority

/-- Actual worst excess in nats. -/
def score (n : Noise) (x y : ℝ) (useGate : Bool) : ℝ :=
  if useGate then gate n else cost n.p x y

variable {n : Noise} {b : ℕ} {x y : ℚ} {c : Prices}

theorem Below.le_score {a d : ℝ} (h : Below n a d) (flag : Bool) :
    optimum n ≤ score n a d flag := by
  refine h.bracket.trans ?_
  rw [upperEnd,score]
  split
  · exact min_le_left _ _
  exact min_le_right _ _

namespace Accurate
variable (h : Accurate n b x y c)
include h

theorem priority :
    |(c.priority : ℝ) - cost n.p x y| ≤ 5 * unitError b := by
  have f := abs_le.mp h.f
  have g := abs_le.mp h.g
  have j := abs_le.mp h.j
  have u := unitError_pos b
  rw [Prices.priority,cost,Rat.cast_max,Rat.cast_max,abs_le,le_sub_iff_add_le,
    sub_le_iff_le_add,← max_add_add_left, ← max_add_add_left,
    ← max_add_add_left, ← max_add_add_left]
  constructor <;> refine max_le_max (max_le_max ?_ ?_) ?_ <;>
    linarith only [f.1,f.2,g.1,g.2,j.1,j.2,u]

theorem best :
    (c.best : ℝ) ≤ upperEnd n x y + 5 * unitError b := by
  rw [Prices.best,Rat.cast_min,upperEnd, ← min_add_add_right]
  exact min_le_min (show (c.gate : ℝ) ≤ gate n + _ by
    linarith only [(abs_le.mp h.a).2,unitError_pos b])
    (by linarith only [(abs_le.mp h.priority).2])

theorem score_le :
    score n x y c.useGate ≤ c.best + 5 * unitError b := by
  simp only [score,Prices.useGate,Prices.best,decide_eq_true_eq]
  split
  · rename_i l
    rw [min_eq_left l]
    linarith only [(abs_le.mp h.a).1,unitError_pos b]
  rename_i r
  rw [min_eq_right (le_of_not_ge r)]
  linarith only [(abs_le.mp h.priority).1]

end Accurate

end Rati.Condensation.NoisyParity.Masks.Priority.Search
