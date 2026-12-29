/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PowerReward
import RatiSLT.PriorCriteria
import RatiSLT.ProbeOscillation

/-! # What a growing adaptive history tells a learner with a general prior

The full-measure event is chosen before the reward prior. The amplitude
in the latent experiment is independent of reward and uniform on [-1,1].
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open ProductModel ScaleIdentity Local
variable {μ : Measure ℝ} {g : ℝ → ℝ} {p q : ℝ}

def directLoss (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (μ : Measure ℝ) (n : ℕ) :=
  priorCost μ (H.signalLikelihood X n ω)

def latentLoss (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (μ : Measure ℝ) (n : ℕ) :=
  priorCost μ (slice (H.signalLikelihood X n ω))

namespace Typical
variable (ht : H.Typical X ω)
include ht

theorem prior_criteria [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0) :
    (Tendsto (H.directLoss X ω μ) atTop (𝓝 0) ↔ 0 ∈ μ.support) ∧
    (Tendsto (H.latentLoss X ω μ) atTop (𝓝 0) ↔ inverseMass μ = ∞) :=
  ⟨ht.approx.direct_iff hμ, ht.approx.latent_iff hμ⟩

theorem inverse_limit [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
    (hf : inverseMass μ ≠ ∞) :
    Tendsto (H.latentLoss X ω μ) atTop
      (𝓝 ((∫ x in ProductModel.unitInterval, |x| ∂μ) / (inverseMass μ).toReal)) :=
  ht.approx.latent_limit_cost hμ hf

theorem uniform_tilt [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
    (hf : inverseMass μ ≠ ∞) (r s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : ℝ → ℝ, Measurable g →
      (∀ x ∈ ProductModel.unitInterval, g x ∈ Icc r s) →
      |posteriorMean μ ProductModel.unitInterval g (slice (H.signalLikelihood X n ω)) -
        posteriorMean μ ProductModel.unitInterval g reciprocalWeight| < ε := by
  filter_upwards [ht.approx.latent_uniform hμ hf r s hε] with n hn g hg hb
  exact hn g hg.aestronglyMeasurable ((ae_restrict_mem measurableSet_Icc).mono hb)

theorem power_limit (hp : -1 < p) :
    Tendsto (H.directLoss X ω (powerMeasure p)) atTop (𝓝 0) ∧
    Tendsto (H.latentLoss X ω (powerMeasure p)) atTop (𝓝 (max p 0 / (max p 0 + 2))) := by
  have := powerMeasure_finite hp
  have hh := ht.prior_criteria (powerMeasure_mass p)
  refine ⟨hh.1.mpr (powerMeasure_support p), ?_⟩
  rcases lt_or_ge 0 p with he | he
  · rw [max_eq_left he.le, ← powerMeasure_loss he]
    exact ht.inverse_limit (powerMeasure_mass p) (powerMeasure_criterion.mpr he)
  rw [max_eq_right he, zero_div]
  exact hh.2.mpr (by_contra fun hn => he.not_gt (powerMeasure_criterion.mp hn))

theorem power_tilt (hp : 0 < p) (r s : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : ℝ → ℝ, Measurable g →
      (∀ x ∈ ProductModel.unitInterval, g x ∈ Icc r s) →
      |posteriorMean (powerMeasure p) ProductModel.unitInterval g
        (slice (H.signalLikelihood X n ω)) -
        posteriorMean (powerMeasure (p - 1)) ProductModel.unitInterval g 1| < ε := by
  have := powerMeasure_finite (a := p) (by linarith)
  simpa only [powerMeasure_tilt] using ht.uniform_tilt
    (powerMeasure_mass p) (powerMeasure_criterion.mpr hp) r s hε

end Typical

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_prior_criteria (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ μ : Measure ℝ, IsFiniteMeasure μ →
      μ ProductModel.unitInterval ≠ 0 →
      (Tendsto (H.directLoss X ω μ) atTop (𝓝 0) ↔ 0 ∈ μ.support) ∧
      (Tendsto (H.latentLoss X ω μ) atTop (𝓝 0) ↔ inverseMass μ = ∞) := by
  filter_upwards [hx.ae_typical hb] with ω hω h μ _ hμ
  exact (hω h).prior_criteria hμ

end Rati.SLT.DiscountProbe.ProbePlan
