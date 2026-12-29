/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CriticalMaximum

/-! # Small Bayes risk and large worst loss at the same price

An atom-free rule learns uniformly at every fixed positive
multiple of the critical price. The rule protecting a fixed
positive atom can fail despite vanishing integrated regret.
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

theorem critical_average_zero (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    Tendsto (bestRisk S (equalMeanPrior p uniformWeight 0) C) atTop (𝓝 0) := by
  have ht := (critical_window hi hs).grows hs
  refine ((transition_limit hi hs hp hp' hb he).div_atTop ht).congr' ?_
  filter_upwards [ht.eventually (eventually_gt_atTop 0)] with n hn
  exact mul_div_cancel_left₀ _ hn.ne'

theorem zero_atom_maximum (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => posteriorMaximum S 0 n (C n)) atTop (𝓝 0) := by
  have hh := (Rati.Math.tendsto_min_zero_iff zero_lt_one).mpr ht
  exact (segment_posterior_rate hi hs hc).tendsto_zero_iff.mpr hh

theorem prediction_split (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hb : 0 < b)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    Tendsto (bestRisk S (equalMeanPrior p uniformWeight 0) C) atTop (𝓝 0) ∧
    Tendsto (fun n => posteriorMaximum S p n (C n)) atTop (𝓝 (4 * max (b - 1) 0)) ∧
    Tendsto (fun n => posteriorMaximum S 0 n (C n)) atTop (𝓝 0) := by
  have h := (critical_window hi hs).of_ratio hs hb he
  have hc := (h.grows hs).eventually (eventually_ge_atTop 2)
  have ht := bounded_ratio_cost hi hs (hc.mono fun _ h => zero_le_two.trans h)
    (by positivity : 0 < b + 1) (he.eventually (ge_mem_nhds (by linarith)))
  exact ⟨critical_average_zero hi hs hp hp' hb he,
    maximum_critical_limit hi hs hp hp' hc he, zero_atom_maximum hi hs hc ht⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
