/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RiskProfileLimit
import RatiSLTExamples.ContaminationScore
import RatiSLTExamples.FisherRootRisk

/-! # Fisher normalization of the actual posterior decision

Using exact information as the scale changes the logarithm
of the prior stake as well as the unit of regret.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {C : ℕ → ℝ} {P : ℕ → unitInterval} {p : unitInterval} {c : ℝ}

def fisherScale (S : Schedule) (n : ℕ) := √(S.contaminationFisher n)

def fisherCenter (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  scoreCenter (fisherScale S n) (switchPoint c) (switchLog p (S.contaminationFisher n) c)

def fisherGap (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  fisherCenter S p n c - fisherScale S n * switchPoint c

def posteriorFrequency (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  frequency (contaminationLaw S n) (posteriorSwitch S p n c)

theorem fisherGap_eq (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :
    fisherGap S p n c =
      max (√(2 * switchLog p (S.contaminationFisher n) c) -
        √(S.contaminationFisher n) / (1 + c)) 0 := by
  rw [div_eq_mul_inv]
  exact scoreGap_eq _ _ _

theorem fisherGap_nonneg (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :
    0 ≤ fisherGap S p n c := by
  rw [fisherGap_eq]
  exact le_max_right _ _

theorem fisherScale_sq (S : Schedule) (n : ℕ) :
    fisherScale S n ^ 2 = S.contaminationFisher n := sq_sqrt (S.fisher_nonneg n)

theorem scored_signs (hi : BoundedInfo S) :
    ∃ K, ScoredFamily (contaminationLaw S) (contaminationScore S) K (fisherScale S) := by
  obtain ⟨K, hk, h⟩ := contamination_score hi
  refine ⟨K, hk.le, .of_forall fun n => ?_, .of_forall (continuous_contaminationLaw S)⟩
  rw [fisherScale_sq]
  exact h n

theorem posterior_profile (hp : p.val < 1) (hn : 0 < S.contaminationFisher n) (hc : 0 ≤ c) :
    ProfileAt (contaminationLaw S n) (posteriorSwitch S p n c)
      (fisherScale S n) (switchPoint c) (switchLog p (S.contaminationFisher n) c)
      (fisherCenter S p n c) := by
  refine ⟨switch_mem hc, switchLog_nonneg p hn.le hc, rfl, ?_⟩
  rw [fisherScale_sq]
  exact posterior_optimal_at hp hn hc

theorem fisher_normalized (hp : p.val < 1) (hn : 0 < S.contaminationFisher n) (hc : 0 ≤ c) :
    switchRisk S p n c / fisherUnit S p n c =
      2 * Switch.loss (contaminationLaw S n) (posteriorSwitch S p n c)
        (fisherScale S n ^ 2) (switchLog p (S.contaminationFisher n) c) (switchPoint c) := by
  rw [fisherScale_sq, fisherUnit, mul_div_assoc]
  exact posterior_normalized_at hp hn hc

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
