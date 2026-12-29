/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.AbsoluteMismatch

/-! # Maximum absolute regret over all spike weights

For a fixed randomized rule the maximum over evaluation
priors is attained at an endpoint. It is within a factor two
of the regret at weight one half, including at finite horizons.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

def priorRisk (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) (q : unitInterval) :=
  predictionRisk S (equalMeanPrior q uniformWeight 0) C f n

def maximumPriorRisk (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :=
  max (priorRisk S C f n 0) (priorRisk S C f n 1)

theorem priorRisk_nonneg (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ)
    (q : unitInterval) : 0 ≤ priorRisk S C f n q :=
  ((S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _).trans
    (mixed_optimal_lower f q C n)

theorem priorRisk_affine (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ)
    (q : unitInterval) :
    priorRisk S C f n q =
      q.val * priorRisk S C f n 1 + (1 - q.val) * priorRisk S C f n 0 := by
  unfold priorRisk
  rw [mixed_decomposition S C f n q, mixed_decomposition S C f n 1,
    show (1 : unitInterval).val = 1 from rfl]
  ring

theorem priorRisk_le_maximum (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ)
    (q : unitInterval) : priorRisk S C f n q ≤ maximumPriorRisk S C f n := by
  rw [priorRisk_affine S C f n q]
  have h₁ : priorRisk S C f n 1 ≤ maximumPriorRisk S C f n := le_max_right _ _
  have h₀ : priorRisk S C f n 0 ≤ maximumPriorRisk S C f n := le_max_left _ _
  refine (add_le_add (mul_le_mul_of_nonneg_left h₁ q.property.1)
    (mul_le_mul_of_nonneg_left h₀ (sub_nonneg.mpr q.property.2))).trans_eq ?_
  ring

theorem maximumPriorRisk_attained (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :
    ∃ q, priorRisk S C f n q = maximumPriorRisk S C f n := by
  rcases le_total (priorRisk S C f n 0) (priorRisk S C f n 1) with he|he
  · exact ⟨1, (max_eq_right he).symm⟩
  exact ⟨0, (max_eq_left he).symm⟩

theorem maximumPriorRisk_half (S : Schedule) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :
    maximumPriorRisk S C f n ≤ 2 * priorRisk S C f n (windowAtom S 0 n) := by
  rw [priorRisk_affine S C f n (windowAtom S 0 n)]
  have h₀ := priorRisk_nonneg S C f n 0
  have h₁ := priorRisk_nonneg S C f n 1
  simp only [windowAtom, zero_mul, exp_zero]
  exact max_le (by linarith) (by linarith)

theorem AtOffset.priorRisk_half_pos (h : AtOffset S C u) (f : Predictor S) :
    ∀ᶠ n in atTop, 0 < priorRisk S C f n (windowAtom S 0 n) := by
  filter_upwards [h.positive (windowAtom_odds h.pooled 0) f, h.price,
    h.pooled.exposure.eventually (eventually_gt_atTop 0)] with n hn hc hb
  rw [scaledPolicy] at hn
  have ha := (lt_div_iff₀ (fisherUnit_pos (windowAtom_mem S 0 n).2 hb hc)).mp
    ((half_pos one_pos).trans hn)
  rwa [zero_mul] at ha

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
