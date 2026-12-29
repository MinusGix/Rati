/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CutoffAverage

/-! # Constant-factor Bayes performance below the transition

If the evaluation prior does not move the effective
switch, a single cutoff prior achieves both the Bayes
average rate and the minimax worst rate. The comparison
holds at finite horizons.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {n : ℕ} {p : unitInterval} {c k L U D d : ℝ}

theorem endpoint_stake_le (hl : 0 < L) (hd : 0 ≤ d) (hu : U ≤ D) (he : D ≤ L * d) :
    (exp U - 1) * exp (-D) ≤ max L 1 * min d 1 := by
  have ht : (exp U - 1) * exp (-D) ≤ 1 - exp (-D) := by
    rw [sub_mul, one_mul, ← exp_add]
    exact sub_le_sub (exp_le_one_iff.mpr (by linarith)) le_rfl
  refine ht.trans ?_
  rw [mul_min_of_nonneg _ _ (le_max_of_le_left hl.le), mul_one]
  refine le_min (le_trans ?_ (he.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hd)))
    ((sub_le_self 1 (exp_pos _).le).trans (le_max_right _ _))
  linarith only [add_one_le_exp (-D)]

theorem cutoff_bayes_proxy (h : Geometry (contaminationLaw S n) (S.exposure n) k L)
    (hl : 0 < L) (hn : 0 < S.exposure n) (hc : 2 ≤ c) (hp : p.val < 1)
    (hu : switchLog p (S.exposure n) c ≤ switchKL S n c) :
    uniformProxy S p n c ≤ max L 1 * ((1 - p.val) * switchScale (S.exposure n) c) := by
  have hc' := zero_le_two.trans hc
  have he : switchKL S n c ≤ L * switchDistance (S.exposure n) c := by
    rw [switchKL_eq S n hc', switchDistance, ← mul_assoc]
    exact (h.bounds ((switch_third hc).trans (by norm_num))).2
  have hd : 0 ≤ switchDistance (S.exposure n) c := mul_nonneg hn.le (sq_nonneg _)
  refine max_le (le_mul_of_one_le_left (mul_nonneg (sub_nonneg.mpr p.property.2)
    (switch_scale_pos hn hc').le) (le_max_right _ _)) ?_
  rw [← switchUnit_min p hn hc', mul_left_comm]
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left (endpoint_stake_le hl hd hu he)
    (switchUnit_nonneg p hn.le hc'))
  rw [← mul_assoc, ← switchLog_eq hp hn hc']

theorem cutoff_bayes (hi : BoundedInfo S) :
    ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (C : ℕ → ℝ), 2 ≤ C n →
      ∀ p : unitInterval, p.val < 1 →
      switchLog p (S.exposure n) (C n) ≤ switchKL S n (C n) →
      predictionRisk S (equalMeanPrior p uniformWeight 0) C (cutoffRule S C) n ≤
        K * bestRisk S (equalMeanPrior p uniformWeight 0) C n := by
  obtain ⟨_, _, L, hl, h⟩ := contamination_geometry hi
  obtain ⟨K, hk, g⟩ := cutoff_average hi
  obtain ⟨d, hd, hs⟩ := switch_scale_lower hi
  have hm : 0 < max L 1 := lt_max_of_lt_right zero_lt_one
  refine ⟨K * max L 1 / d, by positivity, fun n hn C hc p hp hu =>
    (g n hn C hc p).trans ((mul_le_mul_of_nonneg_left
      (cutoff_bayes_proxy (h n) hl hn hc hp hu) hk.le).trans ?_)⟩
  rw [div_mul_eq_mul_div, le_div_iff₀ hd]
  change _ ≤ _ * switchRisk S p n (C n)
  linarith only [mul_le_mul_of_nonneg_left (hs n hn p _ hc) (mul_pos hk hm).le]

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
