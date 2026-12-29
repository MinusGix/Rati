/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FixedAtomPrice

/-! # The limiting curve for worst conditional regret

On the learnable range, the positive excess of the relative
price controls the square root of worst regret. The criterion
for convergence to zero needs no price limit.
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

theorem maximum_root (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0)) :
    Tendsto (fun n => √(posteriorMaximum S p n (C n)) -
      √(excessCost (C n / criticalSwitch S n))) atTop (𝓝 0) := by
  have hc' := hc.mono fun _ h => zero_le_two.trans h
  have hu := ((hs.exposure.eventually (eventually_gt_atTop 0)).and hc').mono
    fun _ h => switchLog_root hp' le_rfl h.1 h.2
  exact maximum_proxy hi hs (fun _ => p) (.of_forall fun _ => hp') hc
    (radius_exact hi hs (fun _ => p) hc' hu) ht (fixed_radius_ratio hi hs hp hp' hc' ht)

theorem maximum_limit (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (ht : Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0))
    (he : Tendsto (fun n => C n / criticalSwitch S n) atTop (𝓝 b)) :
    Tendsto (fun n => posteriorMaximum S p n (C n)) atTop (𝓝 (excessCost b)) := by
  have hl : Continuous excessCost := by unfold excessCost; fun_prop
  have h₁ := maximum_root hi hs hp hp' hc ht
  have h₂ := (hl.continuousAt.tendsto.comp he).sqrt
  have h := (h₁.add h₂).pow 2
  rw [zero_add, sq_sqrt (excessCost_nonneg b)] at h
  refine h.congr' ?_
  filter_upwards [hc] with n hn
  rw [Function.comp_apply, sub_add_cancel]
  exact sq_sqrt (segmentMaximum_nonneg S n (zero_le_two.trans hn) (posteriorSwitch S p n (C n)))

theorem maximum_zero_iff (hi : BoundedInfo S) (hs : Pooled S 1)
    (hp : 0 < p.val) (hp' : p.val < 1) (hc : ∀ᶠ n in atTop, 2 ≤ C n) :
    Tendsto (fun n => posteriorMaximum S p n (C n)) atTop (𝓝 0) ↔
    Tendsto (fun n => resolutionCost (S.exposure n) (C n)) atTop (𝓝 0) ∧
      Tendsto (fun n => max (C n / criticalSwitch S n - 1) 0) atTop (𝓝 0) := by
  rw [posterior_maximum_iff hi hs (fun _ => p) hc, and_iff_right
    (show ∀ᶠ _ : ℕ in atTop, p.val < 1 from .of_forall fun _ => hp')]
  apply and_congr_right
  intro ht
  have h := shift_proxy (P := fun _ => p) hc
    (fixed_radius_ratio hi hs hp hp' (hc.mono fun _ h => zero_le_two.trans h) ht)
  constructor
  · intro hg
    have he := (hg.sub h).div_const 4
    rw [sub_zero, zero_div] at he
    refine he.congr fun n => ?_
    simp only [sub_sub_cancel, excessCost]
    ring
  intro he
  simpa only [excessCost, sub_add_cancel, mul_zero, add_zero] using h.add (he.const_mul 4)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
