/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PosteriorDisagreement

/-! # Maximum conditional regret for the contamination family

The supremum ranges over true fractions, for a single rule
fixed before choosing the fraction. This reverses the order
of optimization used when taking the worst prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p : unitInterval} {c k L B U : ℝ} {C : ℕ → ℝ} {P : ℕ → unitInterval}
variable {a b r u v A J : ℝ} {X : ℕ → ℝ}
variable {V : Schedule}

def segmentMaximum (S : Schedule) (n : ℕ) (c : ℝ) (f : S.Retained n → Bool) :=
  4 * (1 + c) * maxCut (contaminationLaw S n) f (switchPoint c)

def posteriorMaximum (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  segmentMaximum S n c (posteriorSwitch S p n c)

theorem segmentMaximum_nonneg (S : Schedule) (n : ℕ) (hc : 0 ≤ c) (f : S.Retained n → Bool) :
    0 ≤ segmentMaximum S n c f :=
  mul_nonneg (by positivity) (maxCut_nonneg (continuous_contaminationLaw _ _) _ _)

theorem segmentMaximum_spec (S : Schedule) (n : ℕ) (hc : 0 ≤ c) (f : S.Retained n → Bool) :
    IsGreatest (range fun v => (S.pooled n (equalMeanPath 0 v)).expect
      (fun y => prediction.regret c (equalMeanPath 0 v) (f y))) (segmentMaximum S n c f) := by
  have he (v) : (S.pooled n (equalMeanPath 0 v)).expect
      (fun y => prediction.regret c (equalMeanPath 0 v) (f y)) =
      4 * (1 + c) * cutRisk (contaminationLaw S n) f (switchPoint c) v := by
    simp only [switch_regret hc, ProbDist.expect_const_mul]
    rfl
  simp_rw [he]
  constructor
  · obtain ⟨v, hv⟩ := maxCut_attained (continuous_contaminationLaw S n) f (switchPoint c)
    exact ⟨v, congrArg (4 * (1 + c) * ·) hv.symm⟩
  rintro _ ⟨v, rfl⟩
  exact mul_le_mul_of_nonneg_left (cutRisk_le_maxCut (continuous_contaminationLaw _ _) _ _ _)
    (by positivity)

def populationShift (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  4 * (1 + c) * (effectiveSwitch S p n c - switchPoint c)

def scaledError (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  4 * (1 + c) * actionError S p n c

theorem posteriorMaximum_bound (hi : BoundedInfo S) (hp : p.val < 1)
    (hn : 0 < S.exposure n) (hc : 2 ≤ c) :
    |posteriorMaximum S p n c - populationShift S p n c| ≤ scaledError S p n c +
      √(4 * (populationShift S p n c * scaledError S p n c)) := by
  have hc' := zero_le_two.trans hc
  exact maxCut_displacement (continuous_contaminationLaw S n) (switch_mem hc').1
    (le_max_right _ _) ((effectiveSwitch_mem hi p n hc).2.trans (by norm_num))
    (posterior_pointwise hi hp hn hc) (by positivity)

theorem populationShift_le (hi : BoundedInfo S) (hp : p.val < 1)
    (hn : 0 < S.exposure n) (hc : 2 ≤ c) :
    populationShift S p n c ≤ 2 * (posteriorMaximum S p n c + scaledError S p n c) := by
  have hc' := zero_le_two.trans hc
  have hh := maxCut_half (continuous_contaminationLaw S n) (switch_mem hc').1
    (le_max_right _ _) ((effectiveSwitch_mem hi p n hc).2.trans (by norm_num))
    (posterior_pointwise hi hp hn hc)
  exact (mul_le_mul_of_nonneg_left hh
    (by positivity : 0 ≤ 4 * (1 + c))).trans_eq (by
      unfold posteriorMaximum segmentMaximum scaledError actionError
      ring)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
