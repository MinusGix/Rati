/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MaximumCurve

/-! # The price threshold for uniform prediction

For each fixed prior with a nontrivial atom, uniform
consistency is equivalent to vanishing relative price
excess. Every finite limiting price ratio gives a limit
for worst regret, even when that limit is positive.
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

theorem bounded_ratio_cost (hi : BoundedInfo S) (hs : Pooled S 1)
    (hc : ∀ᶠ n in atTop, 0 ≤ C n) (hb : 0 < b)
    (hh : ∀ᶠ n in atTop, C n / criticalSwitch S n ≤ b) :
    Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0) := by
  obtain ⟨L, hl, h⟩ := contamination_info hi
  have ha := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (tendsto_sqrt_atTop.comp hs.exposure)
  have hd := (tendsto_const_nhds (x := b * √L)).div_atTop
    (tendsto_sqrt_atTop.comp (tendsto_log_atTop.comp hs.exposure))
  have he := ha.add hd
  rw [zero_add] at he
  refine squeeze_zero' (hc.mono fun _ hc' => resolutionCost_nonneg _ hc') ?_ he
  filter_upwards [hs.exposure.eventually (eventually_gt_atTop 1), hh,
    ((critical_window hi hs).grows hs).eventually (eventually_gt_atTop 0)] with n hn h₁ h₂
  have hu := ((div_le_iff₀ h₂).mp h₁).trans
    (mul_le_mul_of_nonneg_left (critical_upper hn (h n)) hb.le)
  have ht := zero_lt_one.trans hn
  simp only [Function.comp_apply, resolutionCost, add_div]
  refine add_le_add le_rfl ((div_le_div_of_nonneg_right hu (sqrt_nonneg _)).trans_eq ?_)
  rw [windowScale]
  field_simp

theorem maximum_critical_iff (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    Tendsto (fun n => posteriorMaximum S p n (C n)) atTop (𝓝 0) ↔
    Tendsto (fun n => max (C n / criticalSwitch S n - 1) 0) atTop (𝓝 0) := by
  rw [maximum_zero_iff hi hs hp hp' hc]
  refine ⟨And.right, fun h => ⟨bounded_ratio_cost hi hs (hc.mono fun _ c =>
    zero_le_two.trans c) zero_lt_two ?_, h⟩⟩
  filter_upwards [h.eventually (ge_mem_nhds zero_lt_one)] with n hn
  linarith only [le_trans (le_max_left _ _) hn]

theorem maximum_critical_limit (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    Tendsto (fun n => posteriorMaximum S p n (C n)) atTop (𝓝 (4 * max (b - 1) 0)) := by
  have hh : b < |b| + 1 := lt_of_le_of_lt (le_abs_self _) (by linarith)
  exact maximum_limit hi hs hp hp' hc
    (bounded_ratio_cost hi hs (hc.mono fun _ c => zero_le_two.trans c)
      (by positivity : 0 < |b| + 1) (he.eventually (ge_mem_nhds hh))) he

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
