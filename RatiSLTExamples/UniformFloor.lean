/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.UniformProxy

/-! # A sharp lower bound up to arbitrarily small changes of power

Neither the required worst-regret tolerance nor the comparison
constant depends on the price or the evaluation weight.
No convergence assumption on either sequence is used.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Panels Switch Real Asymptotics
open scoped Topology

variable {S : Schedule} {C : ℕ → ℝ} {f : Predictor S} {a : ℝ}

theorem uniform_floor (hi : BoundedInfo S) (ha : 1 < a) :
    ∃ u > (0 : ℝ), ∃ K > (0 : ℝ), ∀ n, 0 < S.exposure n → ∀ (C : ℕ → ℝ), 2 ≤ C n →
      ∀ (f : Predictor S), mixedMaximum S C f n ≤ u → ∀ p : unitInterval,
      uniformProxy S p n (C n) ^ a ≤
        K * predictionRisk S (equalMeanPrior p uniformWeight 0) C f n := by
  obtain ⟨u, hu, K, hk, h⟩ := endpoint_floor hi ha
  obtain ⟨L, hl, g⟩ := slab_floor hi
  refine ⟨u, hu, max K L, lt_max_of_lt_left hk, fun n hn C hc f hm p => ?_⟩
  have hc' := zero_le_two.trans hc
  have hr := average_nonneg S p C f n
  unfold uniformProxy
  rcases le_total ((1 - p.val) * switchScale (S.exposure n) (C n))
      (p.val * exp (-switchKL S n (C n))) with he|he
  · rw [max_eq_right he, mul_rpow p.property.1 (exp_pos _).le, ← Real.exp_mul, neg_mul,
      mul_comm _ a]
    refine (mul_le_mul_of_nonneg_right (rpow_le_self_of_le_one p.property.1 p.property.2 ha.le)
      (exp_pos _).le).trans ?_
    exact (h n hn C hc f hm p).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hr)
  rw [max_eq_left he]
  have hd := sub_nonneg.mpr p.property.2
  have ht := (switch_scale_pos hn hc').le
  have hs := (mul_le_of_le_one_left ht (sub_le_self _ p.property.1)).trans
    ((min_le_left _ _).trans (switch_mem hc').2)
  exact (rpow_le_self_of_le_one (mul_nonneg hd ht) hs ha.le).trans
    ((g n hn C hc p f).trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hr))

def varyingRisk (S : Schedule) (P : ℕ → unitInterval) (C : ℕ → ℝ) (f : Predictor S) (n : ℕ) :=
  predictionRisk S (equalMeanPrior (P n) uniformWeight 0) C f n

theorem proxy_floor (hi : BoundedInfo S) (hs : Pooled S 1) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n) (hf : Tendsto (mixedMaximum S C f) atTop (𝓝 0))
    (ha : 1 < a) :
    (fun n => uniformProxy S (P n) n (C n) ^ a) =O[atTop] varyingRisk S P C f := by
  obtain ⟨u, hu, K, _, h⟩ := uniform_floor hi ha
  refine IsBigO.of_bound K ?_
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 0), hc,
    hf.eventually (ge_mem_nhds hu)] with n hn hc' hm
  rw [Real.norm_of_nonneg (rpow_nonneg (uniformProxy_nonneg _ hn (zero_le_two.trans hc')) _),
    Real.norm_of_nonneg (show 0 ≤ varyingRisk S P C f n from average_nonneg _ _ _ _ _)]
  exact h n hn C hc' f hm _

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
