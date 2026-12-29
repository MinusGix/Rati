/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProjectedSignal
import RatiSLT.AdaptiveSteps
import RatiSLT.MovingSignal
import RatiSLT.RewardEdge

/-! # Small steps along a history

The change in the joint posterior tends to zero uniformly over
unit-bounded measurable payoffs. Individual probes need not vanish.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Occupation MeasureTheory Set Filter BinaryEvidence
open ProductModel ScaleIdentity
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H V : ProbePlan} {ω : Ω} {n : ℕ}
  {μ : Measure ℝ} {u v r p : ℝ} {g : ℝ → ℝ}
variable [IsFiniteMeasure μ]

/-- Posterior error of the observed product, evaluated under the joint
posterior on reward and amplitude. -/
def productError (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (μ : Measure ℝ) :=
  H.signalPosterior X ω (jointPrior μ) rewardSquare
    (fun w => |jointSignal w - projectedSignal μ u|) jointSignal

theorem ConsistentScore.product_limit (h : H.ConsistentScore u X ω)
    (hu : |u| ≤ 1) (hμ : μ ProductModel.unitInterval ≠ 0) :
    Tendsto (H.productError u X ω μ) atTop (𝓝 0) :=
  projection_recovers hμ (D := H.designs X ω) (A := records X ω)
    (fun _ => h.bounded.probes_le _) hu h.strength_top h.score_strength

theorem bounded_slice (μ : Measure ℝ) [IsFiniteMeasure μ] (hg : Measurable g)
    (hb : ∀ x ∈ ProductModel.unitInterval, |g x| ≤ 1) {F : ℝ → ℝ} (hc : Continuous F) :
    posteriorMean (jointPrior μ) rewardSquare (fun w => g w.1) (fun w => F (jointSignal w)) =
      posteriorMean μ ProductModel.unitInterval g (slice F) := by
  have hs : IsCompact rewardSquare := isCompact_Icc.prod isCompact_Icc
  have hi := (hc.comp continuous_jointSignal).continuousOn.integrableOn_compact
    (μ := jointPrior μ) hs
  have hu := hi.bdd_mul (hg.comp measurable_fst).aestronglyMeasurable
    ((ae_restrict_mem hs.measurableSet).mono fun w hw => by
      rw [Real.norm_eq_abs]
      exact hb w.1 hw.1)
  unfold posteriorMean jointPrior rewardSquare
  erw [setIntegral_prod _ hu, setIntegral_prod _ hi]
  simp only [integral_const_mul, slice, jointSignal, Function.comp_apply]

theorem Bounded.steps (h : H.Bounded) (X : ℕ → Ω → Bool) (ω : Ω)
    (hμ : μ ProductModel.unitInterval ≠ 0) (hg : Measurable g)
    (hb : ∀ x ∈ ProductModel.unitInterval, |g x| ≤ 1) :
    Tendsto (fun n => H.latentReport X ω μ g (n + 1) - H.latentReport X ω μ g n)
      atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [h.uniform_steps (joint_interval hμ) X ω ε he] with n hn
  have hh := hn (fun w => g w.1) (hg.comp measurable_fst).aestronglyMeasurable
    ((ae_restrict_mem (measurableSet_Icc.prod measurableSet_Icc)).mono fun w hw => hb w.1 hw.1)
  simp only [signalPosterior, signalLikelihood, bounded_slice μ hg hb (continuous_likelihood _ _)]
    at hh
  rw [Real.dist_eq, sub_zero]
  exact hh

end Rati.SLT.DiscountProbe.ProbePlan
