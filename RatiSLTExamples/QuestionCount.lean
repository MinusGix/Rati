/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MomentQuestions
import RatiSLTExamples.PanelPooling

/-!
# The same k moments can cost one question or k

Hold the records and all links fixed. Summing the moments allows
a common question. Squaring before summing makes exactly k distinct
questions necessary. Each person still transmits a single bit.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

namespace Pooling

def added (k : ℕ) (x : Signal) := ∑ i : Fin k, power (i.val+1) x

theorem continuous_added (k : ℕ) : Continuous (added k) :=
  continuous_finsetSum _ fun _ _ => continuous_power _

theorem mean_added (k : ℕ) (μ : Population) :
    populationMean (added k) μ = ∑ i : Fin k, moment (i.val+1) μ :=
  integral_finsetSum _ fun i _ => power_integrable (i.val+1) μ

theorem common_sum (k : ℕ) : OneUniform marked design.individual (populationMean (added k)) :=
  (one_mean_iff_adaptive attenuates (continuous_added k)).mpr
    (all_marked (continuous_populationMean (continuous_added k))).adaptive

theorem count_squares {k m : ℕ} (hk : 0 < k) :
    Questions marked design.individual (Fin m) (momentSquares k) ↔ k ≤ m := by
  rw [momentSquares_questions_iff attenuates hk, and_iff_right (every_order k)]

theorem price_of_squaring {k : ℕ} (hk : 0 < k) :
    OneUniform marked design.individual (populationMean (added k)) ∧
    Menu marked design.individual (Fin k) (momentSquares k) ∧
    ¬ Questions marked design.individual (Fin (k-1)) (momentSquares k) :=
  ⟨common_sum k, momentSquares_menu attenuates hk (every_order k) le_rfl,
    fun h => (show k - 1 < k by omega).not_ge ((count_squares hk).mp h)⟩

end Pooling

end Rati.SLT.DiscountProbe.FreshPanel
