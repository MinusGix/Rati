/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SwitchObstruction

/-! # A proxy for average regret under uniform success

The first cost is testing near the oracle switch. The second
costs the probability of rejecting the pure population. Either
may dominate even when the evaluation weight changes with time.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {n : ℕ} {c a : ℝ}

def uniformProxy (S : Schedule) (p : unitInterval) (n : ℕ) (c : ℝ) :=
  max ((1 - p.val) * switchScale (S.exposure n) c)
    (p.val * exp (-switchKL S n c))

theorem uniformProxy_nonneg (p : unitInterval) (hn : 0 < S.exposure n) (hc : 0 ≤ c) :
    0 ≤ uniformProxy S p n c :=
  le_max_of_le_left (mul_nonneg (sub_nonneg.mpr p.property.2) (switch_scale_pos hn hc).le)

theorem uniformProxy_pos (p : unitInterval) (hn : 0 < S.exposure n) (hc : 0 ≤ c) :
    0 < uniformProxy S p n c := by
  rcases p.property.1.eq_or_lt with hp|hp
  · exact lt_max_of_lt_left (mul_pos (by linarith) (switch_scale_pos hn hc))
  exact lt_max_of_lt_right (mul_pos hp (exp_pos _))

theorem average_nonneg (S : Schedule) (p : unitInterval) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :
    0 ≤ predictionRisk S (equalMeanPrior p uniformWeight 0) C f n :=
  (S.pooledFamily n).policyRisk_nonneg (prediction.bounded _).mixed.nonneg _

theorem slab_floor (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (C : ℕ → ℝ), 2 ≤ C n →
      ∀ (p : unitInterval) (f : Predictor S),
      (1 - p.val) * switchScale (S.exposure n) (C n) ≤
        K * predictionRisk S (equalMeanPrior p uniformWeight 0) C f n := by
  obtain ⟨d, hd, h⟩ := switch_scale_lower hi
  refine ⟨d⁻¹, by positivity, fun n hn C hc p f => ?_⟩
  rw [le_inv_mul_iff₀ hd, ← mul_assoc]
  exact (h n hn p _ hc).trans (mixed_optimal_lower _ _ _ _)

theorem endpoint_floor (hi : BoundedInfo S) (ha : 1 < a) :
    ∃ u > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (C : ℕ → ℝ), 2 ≤ C n →
      ∀ (f : Predictor S), mixedMaximum S C f n ≤ u → ∀ p : unitInterval,
      p.val * exp (-(a * switchKL S n (C n))) ≤
        K * predictionRisk S (equalMeanPrior p uniformWeight 0) C f n := by
  obtain ⟨k, hk, L, hl, h⟩ := contamination_geometry hi
  let b := (a - 1) / 2
  have hb : 0 < b := by unfold b; linarith
  let u := min (1 / 2) (b / (3 * (L / k)))
  have hu : 0 < u := by unfold u; positivity
  have he : 3 * u * (L / k) ≤ b := by
    rw [mul_comm 3, mul_assoc]
    exact (le_div_iff₀ (by positivity)).mp (min_le_right _ _)
  let z := exp (4 * (L / k) / b)
  have hz : 0 < z := exp_pos _
  refine ⟨u, hu, z / 2, by positivity, fun n hn C hc f hm p => ?_⟩
  have ht := forced_endpoint (h n) hk hl hn hc ⟨hu, min_le_left _ _⟩ hb he hm
  rw [show 1 + 2 * b = a by unfold b; ring] at ht
  refine (mul_le_mul_of_nonneg_left ht p.property.1).trans ?_
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (endpoint_charge f p C n)
    (by positivity : 0 ≤ z / 2))
  unfold z
  ring

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
