/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelMinimum
import Rati.Condensation.ParitySymmetricLevels
import Rati.Condensation.ParitySymmetricValue

/-!
# Two thresholds on the same curve

The relevant comparison for separate messages uses the price of
disclosing one complete bit. The joint encoder can also use a gate
which costs precisely half as much.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal

/-- The separate-message crossing uses level one. -/
def threshold : Noise := level 1 one_pos

theorem comparison (n : Noise) :
    (balancedCost n < binEntropy n.p ↔ threshold.p < n.p) ∧
    (balancedCost n = binEntropy n.p ↔ n = threshold) ∧
    (binEntropy n.p < balancedCost n ↔ n.p < threshold.p) := by
  simpa only [threshold,one_mul] using level_test n (d := 1) one_pos

theorem equal_cost : balancedCost threshold = binEntropy threshold.p :=
  (comparison threshold).2.1.mpr rfl

theorem saving_iff (n : Noise) : value n < binEntropy n.p ↔ threshold.p < n.p := by
  rw [value,min_lt_iff,lt_self_iff_false,false_or,(comparison n).1]

theorem before {n : Noise} (low : n.p ≤ threshold.p) : value n = binEntropy n.p :=
  (bit_cap n).antisymm (le_of_not_gt fun h => low.not_gt ((saving_iff n).mp h))

theorem after {n : Noise} (high : threshold.p ≤ n.p) : value n = balancedCost n :=
  min_eq_right (le_of_not_gt fun h => high.not_gt ((comparison n).2.2.mp h))

/-- The common binary transition uses exactly half the cost of the bit. -/
theorem gate_level :
    Diagonal.crossing = level (1 / 2) (by norm_num) := by
  apply (level_test Diagonal.crossing (d := 1/2) (by norm_num)).2.1.mp
  rw [balancedCost,balance_eq _ le_rfl,side_bias,gate_bound _ le_rfl]
  ring

theorem threshold_lt_gate : threshold.p < Diagonal.crossing.p := by
  rw [gate_level,threshold,level_order]
  norm_num

/-- Allowing a joint encoder with an identical binary law amounts
to adding exactly one outside option to the separate-message minimum. -/
theorem with_gate (n : Noise) :
    Diagonal.value n = min (binEntropy n.p / 2) (value n) := by
  rw [balance_cost,value,← min_assoc,min_eq_left (half_le_self (entropy_pos n).le)]
  rfl

end Rati.Condensation.NoisyParity.Masks.Parallel
