/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SegmentMaximum

/-! # Conditional performance on a specified population

The coordinate of a population is its fraction of low
signals in units of the oracle threshold. One is the
oracle switch at every price.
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
variable {K d q : ℝ}
variable {v : unitInterval} {Vn : ℕ → unitInterval}

def predictLow (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) (v : unitInterval) :=
  miss (contaminationLaw S n v) (posteriorSwitch S p n c)

def predictHigh (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) (v : unitInterval) :=
  accept (contaminationLaw S n v) (posteriorSwitch S p n c)

def conditionalRisk (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) (v : unitInterval) :=
  (S.pooled n (equalMeanPath 0 v)).expect (fun y =>
    prediction.regret c (equalMeanPath 0 v) (posteriorSwitch S p n c y))

def location (c : ℝ) (v : unitInterval) := (1 + c) * v.val

def effectiveLocation (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  (1 + c) * effectiveSwitch S p n c

theorem conditionalRisk_eq (S : Schedule) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c)
    (v : unitInterval) :
    conditionalRisk S p n c v = 4 * (1 + c) *
      cutRisk (contaminationLaw S n) (posteriorSwitch S p n c) (switchPoint c) v := by
  simp only [conditionalRisk, switch_regret hc, ProbDist.expect_const_mul]
  rfl

theorem conditionalRisk_nonneg (S : Schedule) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c)
    (v : unitInterval) : 0 ≤ conditionalRisk S p n c v := by
  rw [conditionalRisk_eq _ _ _ hc]
  exact mul_nonneg (by positivity) (cutRisk_nonneg _ _ _ _)

theorem conditionalRisk_max (S : Schedule) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c) :
    IsGreatest (range (conditionalRisk S p n c)) (posteriorMaximum S p n c) :=
  segmentMaximum_spec S n hc _

theorem conditionalRisk_low (S : Schedule) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c)
    (v : unitInterval) :
    conditionalRisk S p n c v = 4 * (max (1 - location c v) 0 +
      (location c v - 1) * predictHigh S p n c v) := by
  have ht : 0 ≤ 1 + c := by positivity
  have hw : (1 + c) * switchPoint c = 1 := mul_inv_cancel₀ (by positivity)
  rw [conditionalRisk_eq S p n hc, cutRisk_affine]
  change 4 * (1 + c) * (max (switchPoint c - v.val) 0 +
    (v.val - switchPoint c) * predictHigh S p n c v) = _
  rw [mul_assoc, mul_add, mul_max_of_nonneg _ _ ht, mul_zero, mul_sub, hw,
    ← mul_assoc (1 + c) (v.val - switchPoint c), mul_sub, hw, location]

theorem conditionalRisk_high (S : Schedule) (p : unitInterval) (n : ℕ) (hc : 0 ≤ c)
    (v : unitInterval) :
    conditionalRisk S p n c v = 4 * (max (location c v - 1) 0 +
      (1 - location c v) * predictLow S p n c v) := by
  have he : predictHigh S p n c v + predictLow S p n c v = 1 := accept_add_miss _ _
  rw [conditionalRisk_low S p n hc]
  rcases le_total (location c v) 1 with h|h
  · rw [max_eq_left (sub_nonneg.mpr h), max_eq_right (sub_nonpos.mpr h)]
    linear_combination 4 * (location c v - 1) * he
  rw [max_eq_right (sub_nonpos.mpr h), max_eq_left (sub_nonneg.mpr h)]
  linear_combination 4 * (location c v - 1) * he

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
