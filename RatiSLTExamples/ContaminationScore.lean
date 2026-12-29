/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixtureExpansion
import RatiSLT.CoupledLikelihood
import RatiSLTExamples.ContaminationExpansion

/-! # A uniform quadratic likelihood approximation for retained signs

The budget is at most a fixed multiple of Fisher information,
independently of the horizon. No bound is imposed on the
number of signs in a record.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {L : ℝ}

def contaminationScore (S : Schedule) (n : ℕ) : S.Retained n → ℝ :=
  nullScore (S.people n) (S.person n) (point high) (point low)

theorem record_score_budget {m : ℕ} {d : ℝ} (hi : info m d ≤ L) :
    256 * scoreBudget ((records m d).population (point high))
      ((records m d).population (point low)) ≤
        256 * (81 / 2 * exp (81 / 2 * L)) * info m d := by
  have he := record_moment_bound m 5 d
  norm_num at he
  have hh := (sub_le_sub he (le_refl (1 : ℝ))).trans
    (exp_excess_le (mul_le_mul_of_nonneg_left hi (by norm_num : (0 : ℝ) ≤ 81 / 2))
      (by unfold info; positivity))
  exact (mul_le_mul_of_nonneg_left hh (by norm_num : (0 : ℝ) ≤ 256)).trans_eq (by ring)

theorem panel_score_budget (hi : ∀ i, info (S.m i) (S.d i) ≤ L) (n : ℕ) :
    panelScoreBudget (S.people n) (S.person n) (point high) (point low) ≤
      256 * (81 / 2 * exp (81 / 2 * L)) * S.exposure n := by
  rw [panelScoreBudget, Schedule.exposure, ← Fin.sum_univ_eq_sum_range, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [mul_left_comm (256 * _)]
  exact mul_le_mul_of_nonneg_left (record_score_budget (hi i)) (Nat.cast_nonneg _)

theorem contamination_score (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, QuadraticScore (contaminationLaw S n) (contaminationScore S n)
      (S.contaminationFisher n) (K * S.contaminationFisher n) := by
  obtain ⟨L, hl⟩ := hi
  let K := 256 * (81 / 2 * exp (81 / 2 * L))
  have hk : 0 < K := by unfold K; positivity
  refine ⟨K / 4, by positivity, fun n => ?_⟩
  have he := panel_expansion (S.people n) (S.person_affine n)
    (x := point high) (y := point low) (fun _ _ => record_positive _ _ _)
    (fun _ _ => record_positive _ _ _) (contamination_joint S n)
  refine he.mono ((panel_score_budget hl n).trans ?_)
  change K * _ ≤ _
  linarith only [mul_le_mul_of_nonneg_left (S.fisher_lower n) hk.le]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
