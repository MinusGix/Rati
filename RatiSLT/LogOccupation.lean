/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreTransform
import RatiSLT.ProbeOscillation
import Rati.Learning.OccupationLimit

/-! # An almost-sure central limit theorem for decision reports

Sampling observation counts proportionally to log-information increments
gives the same limiting law as a standard Gaussian score. The result is
pathwise on growing histories of a predictable experiment.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation ProbabilityTheory Local Real
variable {f g : ℝ → ℝ} {w Z A R : ℕ → ℝ} {a b : ℝ}

structure CalibratedPath (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) : Prop
    extends H.Typical X ω where
  moments : HasNormalMoments (H.logStep X ω) (fun i => H.standardized X i ω)

theorem Follows.ae_calibrated [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.CalibratedPath X ω := by
  filter_upwards [hx.ae_typical hb, hx.ae_log_moments hb] with ω hh hm ht
  exact ⟨hh ht, hm ht⟩

namespace CalibratedPath

variable (h : H.CalibratedPath X ω)
include h

theorem weights : Weights (H.logStep X ω) := log_weights h.bounded h.lil.grow

theorem normal :
    SampleLimit (H.logStep X ω) (fun i => H.standardized X i ω) id :=
  h.moments.distribution h.weights

theorem direct : SampleLimit (H.logStep X ω) (H.directLevel X ω) (fun z => 1 + z ^ 2) := by
  apply h.moments.report h.weights (by fun_prop)
  simp only [Real.dist_eq]
  simpa only [abs_zero] using h.toTypical.direct_approx.abs

theorem latent : SampleLimit (H.logStep X ω) (H.latentLevel X ω) logShift := by
  apply h.moments.report h.weights logShift_report.continuous
  simp only [Real.dist_eq]
  simpa only [abs_zero] using h.toTypical.latent_approx.abs

theorem joint : SampleLimit (H.logStep X ω)
    (fun i => (H.directLevel X ω i, H.latentLevel X ω i))
    (fun z => (1 + z ^ 2, logShift z)) := by
  apply h.moments.report h.weights
    ((show Continuous fun z : ℝ => 1 + z ^ 2 by fun_prop).prodMk logShift_report.continuous)
  simp only [Prod.dist_eq, Real.dist_eq]
  simpa only [abs_zero, max_self] using
    h.toTypical.direct_approx.abs.max h.toTypical.latent_approx.abs

theorem score_costs : SampleLimit (H.logStep X ω)
    (fun i => (H.standardized X i ω, H.directLevel X ω i, H.latentLevel X ω i))
    (fun z => (z, 1 + z ^ 2, logShift z)) := by
  apply h.moments.report h.weights
    (continuous_id.prodMk ((show Continuous fun z : ℝ => 1 + z ^ 2 by fun_prop).prodMk
      logShift_report.continuous))
  simp only [Prod.dist_eq, Real.dist_eq, id_eq, sub_self, abs_zero]
  simpa only [abs_zero, max_self] using
    (tendsto_const_nhds (x := (0 : ℝ))).max
      (h.toTypical.direct_approx.abs.max h.toTypical.latent_approx.abs)

end CalibratedPath

end Rati.SLT.DiscountProbe.ProbePlan
