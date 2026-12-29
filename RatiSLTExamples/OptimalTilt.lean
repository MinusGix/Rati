/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.TiltedCutoff

/-! # Simultaneous optimality under a continuous risk budget

At every finite price offset the same rule achieves the
largest feasible correction. It also minimizes log relative
regret at every finite evaluation offset. Both converses
allow randomized predictors and oscillating performance.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule}
variable {n : ℕ} {p q : unitInterval} {P Q : ℕ → unitInterval} {C : ℕ → ℝ}
    {f : Predictor S} {u v z r s a b c K d : ℝ}

theorem AtOffset.capacity (h : AtOffset S C u) (hd : 0 ≤ d) :
    (∃ f : Predictor S, AlarmConfidence S f v ∧
      LossBudget (fun n => scaledPolicy S C f n 0) (1 + d ^ 2)) ↔ v ≤ d - u := by
  rw [h.alarm_frontier, windowPenalty]
  constructor
  · intro he
    by_contra! ht
    have hs : d < max (u + v) 0 := lt_max_of_lt_left (by linarith)
    exact (add_lt_add_right (pow_lt_pow_left₀ hs hd (by decide : 2 ≠ 0)) 1).not_ge he
  intro he
  exact add_le_add_right (pow_le_pow_left₀ (le_max_right _ _) (max_le (by linarith) hd) 2) 1

theorem AtOffset.optimal_tilt (h : AtOffset S C u) (hd : 0 ≤ d) (hq : WindowOdds S Q z) :
    Tendsto (fun n => log (relativeRegret S C (tiltedRule S C d) Q n) / √(log (S.exposure n)))
      atTop (𝓝 (max (u + z - d) 0)) := by
  have he := h.tilt d
  rw [show u + z - d = z - (d - u) by ring]
  exact h.regret_slope he hq (by linarith) (h.posterior he)

theorem AtOffset.test_floor (h : AtOffset S C u) (hd : 0 ≤ d) (hq : WindowOdds S Q z)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) (1 + d ^ 2))
    (hs : s < max (u + z - d) 0) :
    Tendsto (fun n => exp (-s * √(log (S.exposure n))) * relativeRegret S C f Q n)
      atTop atTop := by
  rw [show u + z - d = z - (d - u) by ring] at hs
  have hh : windowPenalty (u + (d - u)) = 1 + d ^ 2 := by
    rw [windowPenalty, show u + (d - u) = d by ring, max_eq_left hd]
  have ht := h.exp_floor hq (hh.symm ▸ hf) (by linarith) hs
  refine (ht.atTop_mul_pos (inv_pos.mpr (windowPenalty_pos _))
    ((h.posterior hq).inv₀ (windowPenalty_pos _).ne')).congr' ?_
  filter_upwards [h.relative hq f] with n hn
  rw [hn, div_eq_mul_inv, mul_assoc]

theorem AtOffset.tilt_floor (h : AtOffset S C u) (hd : 0 ≤ d) (hq : WindowOdds S Q z)
    (hf : LossBudget (fun n => scaledPolicy S C f n 0) (1 + d ^ 2))
    (hs : s < max (u + z - d) 0) :
    ∀ᶠ n in atTop, s < log (relativeRegret S C f Q n) / √(log (S.exposure n)) := by
  filter_upwards [(h.test_floor hd hq hf hs).eventually (eventually_gt_atTop 1),
    h.pooled.exposure.eventually (eventually_gt_atTop 1)] with n hn he
  rw [neg_mul, exp_neg, lt_inv_mul_iff₀ (exp_pos _), mul_one] at hn
  rw [lt_div_iff₀ (sqrt_pos.mpr (log_pos he))]
  exact (lt_log_iff_exp_lt ((exp_pos _).trans hn)).mpr hn

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
