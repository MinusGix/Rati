/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorDomination
import RatiSLT.SliceWeight

/-! # Uniform payoff convergence for finite inverse mass

A single posterior estimate controls all bounded measurable payoffs,
even those chosen after observing the sample.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {g : ℝ → ℝ} {a b : ℝ} {K : ℕ → ℝ → ℝ}

namespace SliceLimit
variable [IsFiniteMeasure μ] (hs : SliceLimit K)
include hs

theorem tv_bound (hμ : μ unitInterval ≠ 0) (hf : inverseMass μ ≠ ∞)
    (hg : AEStronglyMeasurable g (μ.restrict unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict unitInterval, g x ∈ Icc a b) (n : ℕ) :
    |posteriorMean μ unitInterval g (K n) - posteriorMean μ unitInterval g reciprocalWeight| ≤
      (b - a) * (1 - sliceMass μ K n / (inverseMass μ).toReal) := by
  rw [inverseMass_real hf]
  obtain ⟨hz, hi⟩ := inverseMass_finite.mp hf
  apply posteriorMean_domination (hs.cont n).integrableOn_Icc hi
    (ae_of_all _ fun x => (hs.pos n x).le) _ (hs.mass_pos hμ n) hg hb
  filter_upwards [ae_restrict_mem measurableSet_Icc, ae_reward_ne.mpr hz] with x hx hn
  exact hs.bound n x hx hn

theorem uniform (hμ : μ unitInterval ≠ 0) (hf : inverseMass μ ≠ ∞)
    (a b : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : ℝ → ℝ, AEStronglyMeasurable g (μ.restrict unitInterval) →
      (∀ᵐ x ∂μ.restrict unitInterval, g x ∈ Icc a b) →
      |posteriorMean μ unitInterval g (K n) - posteriorMean μ unitInterval g reciprocalWeight| <
        ε := by
  have he := (((hs.finite hf).div_const (inverseMass μ).toReal).const_sub 1).const_mul (b - a)
  rw [← inverseMass_real hf] at he
  have hp := reciprocal_integral_pos hμ hf
  rw [← inverseMass_real hf] at hp
  rw [div_self hp.ne', sub_self, mul_zero] at he
  filter_upwards [he.eventually (gt_mem_nhds hε)] with n hn g hg hb
  exact lt_of_le_of_lt (hs.tv_bound hμ hf hg hb n) hn

theorem finite_payoff (hμ : μ unitInterval ≠ 0) (hf : inverseMass μ ≠ ∞)
    (hg : AEStronglyMeasurable g (μ.restrict unitInterval))
    (hb : ∀ᵐ x ∂μ.restrict unitInterval, g x ∈ Icc a b) :
    Tendsto (fun n => posteriorMean μ unitInterval g (K n)) atTop
      (𝓝 (posteriorMean μ unitInterval g reciprocalWeight)) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [hs.uniform hμ hf a b hε] with n hn
  rw [Real.dist_eq]
  exact hn g hg hb

end SliceLimit
end Rati.SLT.ProductModel
