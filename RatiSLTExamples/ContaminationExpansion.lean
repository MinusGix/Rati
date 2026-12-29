/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchFormula
import RatiSLT.ContaminationFisher

/-! # Uniform expansion of divergence at zero contamination

When information per person is bounded, the cubic remainder
is proportional to exposure, independently of the number
and lengths of the records.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}

theorem contamination_cubic (hi : BoundedInfo S) :
    ∃ A > (0 : ℝ), ∀ n (v : unitInterval), v.val ≤ 1 / 2 →
      |Switch.divergence (contaminationLaw S n) v -
        v.val ^ 2 / 2 * S.contaminationFisher n| ≤ A * S.exposure n * v.val ^ 3 := by
  obtain ⟨L, hl⟩ := hi
  refine ⟨2 * (25 / 2 * exp (25 / 2 * L)), by positivity, fun n v hv => ?_⟩
  rw [Switch.divergence, contamination_joint, contaminationLaw,
    equalMeanPath_zero, S.pooled_joint]
  refine (panel_cubic (S.people n) (S.person_affine n)
    (fun _ _ => record_positive _ _ _) (fun _ _ => record_positive _ _ _)
    ⟨v.property.1, hv⟩).trans ?_
  exact (mul_le_mul_of_nonneg_left (Schedule.excess_upper hl n)
    (mul_nonneg zero_le_two (pow_nonneg v.property.1 3))).trans_eq (by ring)

theorem switch_cubic (hi : BoundedInfo S) :
    ∃ A > (0 : ℝ), ∀ n c, 2 ≤ c →
      |switchKL S n c - switchPoint c ^ 2 / 2 * S.contaminationFisher n| ≤
        A * S.exposure n * switchPoint c ^ 3 := by
  obtain ⟨A, ha, he⟩ := contamination_cubic hi
  refine ⟨A, ha, fun n c hc => ?_⟩
  rw [switchKL_eq _ _ (zero_le_two.trans hc)]
  exact he n _ ((switch_third hc).trans (by norm_num))

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
