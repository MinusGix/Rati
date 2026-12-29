/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FiniteHistory
import RatiSLT.SignalRecovery

/-! # A posterior limit for adaptive plans with finite information

The final posterior depends on the realized design and limiting
score. A common bound controls all bounded measurable signals and
costs and all finite nonzero priors. Only the true signal and the
observations enter the event of probability one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W} {f g : W → ℝ}

def historyError (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (z : ℝ) (n : ℕ) :=
  Real.exp (2 * (2 * |H.scorePath u X n ω - z| +
    2 * (totalStrength (H.realized X ω) - H.info n (history X n ω)))) - 1

namespace FinitePath
variable (hf : H.FinitePath u X ω z)
include hf

theorem error_zero : Tendsto (H.historyError u X ω z) atTop (𝓝 0) := by
  have htail := tendsto_const_nhds (x := totalStrength (H.realized X ω)) |>.sub
    (tendsto_totalStrength hf.summable)
  have ht := ((((hf.limit.sub_const z).abs.const_mul 2).add (htail.const_mul 2)).const_mul 2).rexp
    |>.sub_const 1
  norm_num at ht
  exact ht

theorem posterior_error (hu : |u| ≤ 1) (hS : MeasurableSet S) (hm : μ S ≠ ∞)
    (hp : 0 < μ S) (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf' : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) (n : ℕ) :
    |posteriorMean μ S g (fun w => H.signalLikelihood X n ω (f w)) -
      historyCost μ S g f (H.realized X ω) u z| ≤ H.historyError u X ω z n := by
  have he := cumulative_error hS hm hp hg hg' hf' hb hu hf.summable z n (records X ω n)
  rw [signalLikelihood, designs_eq, historyError, scorePath_eq]
  exact he

theorem posterior_limit (hu : |u| ≤ 1) (hS : MeasurableSet S) (hm : μ S ≠ ∞)
    (hp : 0 < μ S) (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf' : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    Tendsto (fun n => posteriorMean μ S g (fun w => H.signalLikelihood X n ω (f w)))
      atTop (𝓝 (historyCost μ S g f (H.realized X ω) u z)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hf.error_zero.eventually (gt_mem_nhds hε)] with n hn
  rw [Real.dist_eq]
  exact (hf.posterior_error hu hS hm hp hg hg' hf' hb n).trans_lt hn

theorem cost_zero_iff (hu : |u| ≤ 1) (hS : MeasurableSet S) (hm : μ S ≠ ∞)
    (hp : 0 < μ S) (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf' : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1) :
    Tendsto (fun n => posteriorMean μ S g (fun w => H.signalLikelihood X n ω (f w)))
      atTop (𝓝 0) ↔ posteriorMean μ S g 1 = 0 := by
  have ht := hf.posterior_limit hu hS hm hp hg hg' hf' hb
  obtain ⟨hl, hr⟩ := historyCost_prior_comparison hS hm hp hg hg' hf' hb hu hf.summable z
  have hn (L : W → ℝ) (hL : ∀ w, 0 ≤ L w) : 0 ≤ posteriorMean μ S g L :=
    div_nonneg (setIntegral_nonneg hS fun w hw => mul_nonneg (hg' w hw).1 (hL w))
      (integral_nonneg hL)
  constructor
  · intro hh
    rw [tendsto_nhds_unique ht hh, mul_zero] at hr
    exact le_antisymm hr (hn _ fun _ => zero_le_one)
  intro hh
  change posteriorMean μ S g (fun _ => 1) = 0 at hh
  rw [hh, mul_zero] at hl
  have he := le_antisymm hl (hn _ fun _ => (Real.exp_pos _).le)
  rwa [he] at ht

end FinitePath

end Rati.SLT.DiscountProbe.ProbePlan
