/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointRange
import RatiSLT.PosteriorSteps

/-! # Reward limits for a moving true signal

There is a single event for all limiting signals, all nontrivial
finite priors and all continuous tests of the posterior law.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Occupation MeasureTheory Set Filter BinaryEvidence
open ProductModel ScaleIdentity
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H V : ProbePlan} {ω : Ω} {n : ℕ}
  {μ : Measure ℝ} {u v r p : ℝ} {g : ℝ → ℝ}
open Tail SignRule
variable {a b : ℝ}

theorem Bounded.sign_steps [IsFiniteMeasure μ] (hb : H.Bounded)
    (hμ : μ ProductModel.unitInterval ≠ 0) (X : ℕ → Ω → Bool) (ω : Ω) :
    Tendsto (fun n => probability μ (H.signalLikelihood X (n + 1) ω) -
      probability μ (H.signalLikelihood X n ω)) atTop (𝓝 0) := by
  exact hb.steps X ω hμ positiveReward.measurable fun x _ =>
    (abs_of_nonneg (positiveReward.unit x).1).le.trans (positiveReward.unit x).2

theorem Bounded.endpoint_range [IsFiniteMeasure μ] (hb : H.Bounded)
    (h : AtRadius μ (fun n => H.signalLikelihood X n ω)) :
    ∃ a b, EndpointRange μ (fun n => H.signalLikelihood X n ω) a b :=
  h.interval (hb.sign_steps h.nonzero X ω)

theorem ConsistentScore.endpoint_range [IsFiniteMeasure μ] (h : H.ConsistentScore u X ω)
    (hu : |u| ≤ 1) (hμ : μ ProductModel.unitInterval ≠ 0)
    (hp : 0 < priorRadius μ) (hr : priorRadius μ ≤ |u|) :
    ∃ a b, EndpointRange μ (fun n => H.signalLikelihood X n ω) a b :=
  h.bounded.endpoint_range ((h.radial hu).atRadius hμ hp hr)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_moving_endpoints (hx : Follows P (H.varying V) 1 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ u : ℝ, |u| ≤ 1 → H.Approaches V X ω u →
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ ProductModel.unitInterval ≠ 0 →
        0 < priorRadius μ → priorRadius μ ≤ |u| →
        ∃ a b, EndpointRange μ (fun n => H.signalLikelihood X n ω) a b := by
  filter_upwards [hx.ae_moving_score hb] with ω h ht u hu hv μ hi hμ hp hr
  exact (h ht u hv).endpoint_range hu hμ hp hr

theorem Follows.ae_moving_posterior (hx : Follows P (H.varying V) 1 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ u : ℝ, |u| ≤ 1 → H.Approaches V X ω u →
      ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ ProductModel.unitInterval ≠ 0 →
        0 < priorRadius μ → priorRadius μ ≤ |u| → ∀ p, Balanced μ p →
        ∀ g : ℝ → ℝ, Continuous g → Tendsto (H.latentReport X ω μ g) atTop
          (𝓝 (mix p (g (priorRadius μ)) (g (-priorRadius μ)))) := by
  filter_upwards [hx.ae_moving_radial hb] with ω h ht u hu hv μ hi hμ hp hr p hbal g hg
  exact ((h ht u hu hv).atRadius hμ hp hr).posterior hbal hg

end Rati.SLT.DiscountProbe.ProbePlan
