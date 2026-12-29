/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PredictionPrice
import RatiSLT.GapEstimate
import RatiSLT.PanelOverlap

/-! # Prediction with simultaneous variation in cost and sample size

All bounds are for the worst Bayes regret at a finite time.
An arbitrary estimate of the population mean gives an upper bound.
Even when the population is known to be homogeneous, moving two
point masses across the decision threshold forces a noise cost.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}

def risk (S : Schedule) (n : ℕ) (c : ℝ) :=
  (S.pooledFamily n).worstRisk (actionRegret (utility c))

theorem cost_floor (hm : ∀ i, S.m i = 1) (n : ℕ) (hc : 0 < c) :
    residual c ≤ risk S n c :=
  (irreducible hc hm n _).symm.trans_le
    ((S.pooledFamily n).le_worstRisk (bounded_regret (utility_continuous c)) _)

theorem risk_le_mean {e : ℝ} {z : S.Retained n → ℝ}
    (he : ∀ μ, (S.pooled n μ).expect (fun w => |z w - moment 1 μ|) ≤ e)
    (hc : 0 < c) :
    risk S n c ≤ |c - 1| / 4 + 2 * (1 + c) * e := by
  have : Nonempty (ProbabilityMeasure Population) := ⟨⟨Measure.dirac neutral, inferInstance⟩⟩
  refine (S.pooledFamily n).worstRisk_le_estimate (z := fun w => gapLeft c (z w))
    (bounded_regret (utility_continuous c)) (abs_nonneg _) (gap_location c) fun μ => ?_
  have h (a b : ℝ) : |gapLeft c a - gapLeft c b| = 2 * (1 + c) * |a - b| := by
    rw [gapLeft, gapLeft, sub_sub_sub_cancel_right, sub_sub_sub_cancel_right, ← mul_sub,
      abs_mul, abs_of_pos (by positivity : 0 < 2 * (1 + c))]
  simp_rw [h, ProbDist.expect_const_mul]
  exact mul_le_mul_of_nonneg_left (he μ) (by positivity)

theorem direct_upper (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) (hc : 0 < c) :
    risk (oneSign N d) n c ≤ |c - 1| / 4 + 2 * (1 + c) * meanError N d n :=
  risk_le_mean (direct_error N d n) hc

/-- The payoff gap at a homogeneous population. -/
def atSignal (c x : ℝ) := 2 * (1 + c) * x - (c - 1) * (1 + x ^ 2)

theorem gap_point (c : ℝ) (x : Signal) : gap c (point x) = atSignal c x := by
  rw [gap_eq, point_moment, point_moment, pow_one]
  rfl

theorem boundary (hc : c ∈ Icc (1 / 2 : ℝ) 2) :
    ∃ t ∈ Icc (-1 / 2 : ℝ) (1 / 2), atSignal c t = 0 := by
  have h : Continuous (atSignal c) := by unfold atSignal; fun_prop
  apply intermediate_value_Icc (by norm_num : (-1 / 2 : ℝ) ≤ 1 / 2) h.continuousOn
  unfold atSignal
  constructor <;> linarith only [hc.1, hc.2]

theorem signal_slope (hc : c ∈ Icc (1 / 2 : ℝ) 2) {x y : ℝ}
    (hx : -1 ≤ x) (hy : y ≤ 1) (he : x ≤ y) :
    2 * (y - x) ≤ atSignal c y - atSignal c x := by
  have h : 2 ≤ 2 * (1 + c) - (c - 1) * (y + x) := by
    rcases le_total 1 c with hc' | hc'
    · nlinarith only [mul_le_mul_of_nonneg_left
        (show y + x ≤ 2 by linarith) (sub_nonneg.mpr hc')]
    nlinarith only [mul_le_mul_of_nonpos_left
      (show -2 ≤ y + x by linarith) (sub_nonpos.mpr hc'), hc.1]
  refine (mul_le_mul_of_nonneg_right h (sub_nonneg.mpr he)).trans_eq ?_
  unfold atSignal
  ring

open Real in
theorem noise_floor (S : Schedule) (n : ℕ) (hc : c ∈ Icc (1 / 2 : ℝ) 2) :
    exp (-(1 / 4)) / 4 * noiseScale (S.actionBudget n) ≤ risk S n c := by
  obtain ⟨t, ht, he⟩ := boundary hc
  let r := noiseScale (S.actionBudget n)
  have hb := S.actionBudget_nonneg n
  have hr : 0 < r := noiseScale_pos hb
  have hu : r ≤ 1 := noiseScale_le hb
  let x : Signal := ⟨t + r / 2, by constructor <;> linarith only [ht.1, ht.2, hr, hu]⟩
  let y : Signal := ⟨t - r / 2, by constructor <;> linarith only [ht.1, ht.2, hr, hu]⟩
  have hx : r ≤ gap c (point x) := by
    rw [gap_point]
    have h := signal_slope hc (show -1 ≤ t by linarith only [ht.1]) x.property.2
      (by change t ≤ t + r / 2; linarith)
    rw [he] at h
    rw [sub_zero] at h
    exact le_trans (by change r ≤ 2 * (t + r / 2 - t); linarith) h
  have hy : r ≤ utility c (point y) false - utility c (point y) true := by
    rw [← neg_sub, ← gap, gap_point]
    have h := signal_slope hc y.property.1 (show t ≤ 1 by linarith only [ht.2])
      (by change t - r / 2 ≤ t; linarith)
    rw [he] at h
    rw [zero_sub] at h
    exact le_trans (by change r ≤ 2 * (t - (t - r / 2)); linarith) h
  refine le_trans ?_ ((S.pooledFamily n).worstRisk_opposite
    (bounded_regret (utility_continuous c)) hx hy)
  have h : exp (-(1 / 4)) / 2 ≤ 1 - tvDist (S.pooled n (point x)) (S.pooled n (point y)) := by
    refine le_trans ?_ (pooled_point_overlap S n x y)
    rw [show (y.val - x.val) ^ 2 = r ^ 2 by change (t - r / 2 - (t + r / 2)) ^ 2 = r ^ 2; ring]
    gcongr
    linarith only [noiseScale_cost hb]
  exact le_trans (by change exp (-(1 / 4)) / 4 * r ≤ r * (exp (-(1 / 4)) / 2) / 2
                     exact le_of_eq (by ring))
    (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left h hr.le) zero_le_two)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
