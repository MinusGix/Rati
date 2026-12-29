/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PredictiveMoment
import RatiSLT.LossWeight
import Rati.Learning.EmpiricalFrequency

/-! # Predictive identities with a cost-weighted prior

Integrating a posterior mean over any data event amounts to
evaluating its probability with the prior weighted by the cost.
This works even for impossible observations.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y]
    {π : Measure W} [IsProbabilityMeasure π] {g : W → ℝ}
    (P : LawFamily W Y)
    {x : W} {f : Y → ℝ} {t δ : ℝ}
open SingularLearningTheory

theorem BoundedReport.finite_weight (hg : BoundedReport g) :
    IsFiniteMeasure (weightedPrior π g) := by
  obtain ⟨M, _, hm⟩ := hg.bound
  exact ⟨lt_top_iff_ne_top.mpr (weightedPrior_finite MeasurableSet.univ
    (measure_ne_top π _) (fun w _ => (le_abs_self (g w)).trans (hm w)))⟩

theorem integrable_law_expect (μ : Measure W) [IsFiniteMeasure μ] (f : Y → ℝ) :
    Integrable (fun w => (P.law w).expect f) μ := by
  have hi (y : Y) : Integrable (fun w => P.law w y) μ :=
    (integrable_const (1 : ℝ)).mono' (P.measurable y).aestronglyMeasurable
      (.of_forall fun w => by
        rw [Real.norm_of_nonneg ((P.law w).nonneg y)]
        exact (P.law w).le_one y)
  exact integrable_finsetSum _ fun y _ => (hi y).mul_const (f y)

theorem weighted_prediction (hg : BoundedReport g) (hn : ∀ w, 0 ≤ g w) (f : Y → ℝ) :
    (P.average π).expect (fun y => P.posterior π g y * f y) =
      ∫ w, (P.law w).expect f ∂weightedPrior π g := by
  rw [weightedPrior, integral_withDensity_eq_integral_toReal_smul hg.measurable.ennreal_ofReal
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (hn _), smul_eq_mul, ProbDist.expect, Finset.mul_sum,
    ← mul_assoc, ← P.predictiveMoment_eq hg, predictiveMoment, ← integral_mul_const]
  exact (integral_finsetSum _ fun y _ =>
    (P.predictiveMoment_integrable (π := π) hg y).mul_const (f y)).symm

/-- A data event with small posterior cost cannot be common at
many observationally close alternatives of appreciable cost. -/
theorem posterior_small (hg : BoundedReport g) (hn : ∀ w, 0 ≤ g w)
    {s : Set W} (hs : MeasurableSet s)
    (hd : ∀ w ∈ s, tvDist (P.law x) (P.law w) ≤ δ) (ht : 0 ≤ t) :
    (weightedPrior π g).real s *
      ((P.law x).chance (fun y => P.posterior π g y ≤ t) - δ) ≤ t := by
  classical
  let _ := hg.finite_weight (π := π)
  let F (y) : ℝ := if P.posterior π g y ≤ t then 1 else 0
  have hf (y) : 0 ≤ F y := by unfold F; split <;> norm_num
  have hi := P.integrable_law_expect (weightedPrior π g) F
  have hc (w) (hw : w ∈ s) : (P.law x).expect F - δ ≤ (P.law w).expect F := by
    have hh := (abs_expect_sub_le_tvDist (P.law x) (P.law w) F hf
      (fun y => by unfold F; split <;> norm_num)).trans (hd w hw)
    exact sub_le_comm.mp ((le_abs_self _).trans hh)
  have hu := setIntegral_mono_on (integrable_const _) hi.integrableOn hs hc
  rw [setIntegral_const, smul_eq_mul] at hu
  refine (hu.trans (integral_mono_measure Measure.restrict_le_self
    (.of_forall fun w => Finset.sum_nonneg fun y _ =>
      mul_nonneg ((P.law w).nonneg y) (hf y)) hi)).trans ?_
  rw [← P.weighted_prediction hg hn F]
  exact ((P.average π).expect_mono (g := fun _ => t) (fun y => by
    unfold F
    split
    · rwa [mul_one]
    rwa [mul_zero])).trans_eq ((P.average π).expect_const t)

theorem posterior_weight_bound [MeasurableSingletonClass W]
    (hg : BoundedReport g) (hn : ∀ w, 0 ≤ g w) (x : W) (hf : ∀ y, 0 ≤ f y) :
    π.real {x} * (P.law x).expect (fun y => P.posterior π g y * f y) ≤
      ∫ w, (P.law w).expect f ∂weightedPrior π g := by
  rw [← P.weighted_prediction hg hn f, ProbDist.expect, ProbDist.expect, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (P.atom_le_average π x y)
    (mul_nonneg (P.posterior_nonnegative π hn y) (hf y))

end Rati.SLT.LawFamily
