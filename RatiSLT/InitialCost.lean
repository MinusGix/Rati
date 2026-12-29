/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MagnitudeMoment
import RatiSLT.DecisionQueries

/-! # Reading the full magnitude law with initial decisions

Initial comparisons locate the second moment. Equal magnitude laws
then give equal cost on every finite history of the latent model.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}
open ScaleIdentity

variable {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω}

theorem latentLoss_empty (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (μ : Measure ℝ) :
    H.latentLoss X ω μ 0 = priorCost μ 1 := by
  have he : slice (H.signalLikelihood X 0 ω) = fun _ => (2 : ℝ) := by
    ext x
    norm_num [slice, signalLikelihood, likelihood, Real.volume_real_Icc]
  rw [latentLoss, he]
  simpa only [Pi.one_apply, mul_one, priorCost] using
    (posteriorMean_scale (μ := μ) (S := ProductModel.unitInterval) (F := 1)
      (g := fun x => x ^ 2) (by norm_num : (2 : ℝ) ≠ 0))

theorem cost_magnitude (μ : Measure ℝ) {F : ℝ → ℝ} (hc : Continuous F) :
    priorCost μ (slice F) =
      (∫ x, x ^ 2 * slice F x ∂magnitudeLaw μ) / (∫ x, slice F x ∂magnitudeLaw μ) := by
  have hi := continuous_slice hc
  have hj : Continuous (fun x : ℝ => x ^ 2 * slice F x) := by fun_prop
  rw [priorCost, posteriorMean, magnitudeLaw, integral_map (by fun_prop) hj.aestronglyMeasurable,
    integral_map (by fun_prop) hi.aestronglyMeasurable]
  simp only [sq_abs, abs_slice_eq]

theorem latentLoss_of_magnitude (he : magnitudeLaw μ = magnitudeLaw ν)
    (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    H.latentLoss X ω μ n = H.latentLoss X ω ν n := by
  have hc : Continuous (H.signalLikelihood X n ω) := continuous_likelihood _ _
  rw [latentLoss, latentLoss, cost_magnitude μ hc, cost_magnitude ν hc, he]

theorem initial_query (hx : a ∈ Icc (0 : ℝ) 1) (hy : b ∈ Icc (0 : ℝ) 1)
    (he : a < b) : ∃ p, a < signalValue p ∧ signalValue p < b := by
  obtain ⟨p, hp, hp'⟩ := exists_rat_btwn he
  exact ⟨⟨p, hx.1.trans_lt hp, hp'.trans_le hy.2⟩, hp, hp'⟩

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (hm : μ ProductModel.unitInterval = 1) (hn : ν ProductModel.unitInterval = 1)
include hm hn

theorem magnitude_iff_initial :
    magnitudeLaw μ = magnitudeLaw ν ↔
      positiveLaw μ = positiveLaw ν ∧ priorCost μ 1 = priorCost ν 1 := by
  constructor
  · intro he
    exact ⟨by rw [positiveLaw, positiveLaw, he], initial_of_magnitude hm hn he⟩
  rintro ⟨he, hc⟩
  exact (samePositiveLaw_iff.mpr he).initial hm hn hc

theorem magnitude_iff_initial_choices :
    magnitudeLaw μ = magnitudeLaw ν ↔ positiveLaw μ = positiveLaw ν ∧
      ∀ p, (priorCost μ 1 < signalValue p ↔ priorCost ν 1 < signalValue p) := by
  rw [magnitude_iff_initial hm hn]
  refine and_congr_right fun _ => ⟨fun he p => by rw [he], fun hh => ?_⟩
  rcases lt_trichotomy (priorCost μ 1) (priorCost ν 1) with hl | he | hu
  · obtain ⟨p, hp, hp'⟩ := initial_query (initial_range hm) (initial_range hn) hl
    exact (hp'.not_gt ((hh p).mp hp)).elim
  · exact he
  obtain ⟨p, hp, hp'⟩ := initial_query (initial_range hn) (initial_range hm) hu
  exact (hp'.not_gt ((hh p).mpr hp)).elim

end Rati.SLT.DiscountProbe.ProbePlan
