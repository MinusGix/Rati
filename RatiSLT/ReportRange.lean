/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SettledReports

/-! # Finite posterior reports and strict payoff bounds

The likelihood of a finite observation is strictly positive. A
posterior average at either bound of the payoff would force the
payoff to be constant almost everywhere under the original prior.
In particular a nonconvergent report never hits a payoff bound.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Filter Set ProductModel ProductModel.Edge ScaleIdentity
open scoped Topology

variable {μ : Measure ℝ} [IsFiniteMeasure μ] {g : ℝ → ℝ} {a b c : ℝ}
  {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω}
  (hμ : μ ProductModel.unitInterval ≠ 0)
include hμ

theorem latent_bounds (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (hg : Continuous g) (hb : ∀ᵐ x ∂μ.restrict ProductModel.unitInterval, g x ∈ Icc a b)
    (n : ℕ) : H.latentReport X ω μ g n ∈ Icc a b := by
  have hc : Continuous (H.signalLikelihood X n ω) := continuous_likelihood _ _
  have hp := slice_positive hc (likelihood_pos _ _)
  have he := latent_evidence hμ H X ω n
  have hh := (integral_payoff_bounds (continuous_slice hc).integrableOn_Icc
    (ae_of_all _ fun _ => (hp _).le) hg.aestronglyMeasurable hb).2
  exact ⟨(le_div_iff₀ he).mpr hh.1, (div_le_iff₀ he).mpr hh.2⟩

theorem latent_bounded (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (hg : Continuous g) : ∃ M, ∀ n, H.latentReport X ω μ g n ∈ Icc (-M) M := by
  obtain ⟨M, hM⟩ := (isCompact_Icc (a := (-1 : ℝ)) (b := 1)).bddAbove_image hg.abs.continuousOn
    (f := fun x => |g x|)
  exact ⟨M, latent_bounds hμ H X ω hg ((ae_restrict_mem measurableSet_Icc).mono
    fun _ hx => abs_le.mp (hM (mem_image_of_mem _ hx)))⟩

theorem settles_of_constant (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω)
    (he : ∀ᵐ x ∂μ.restrict ProductModel.unitInterval, g x = c) : H.Settles X ω μ g := by
  refine ⟨c, tendsto_const_nhds.congr fun n => ?_⟩
  rw [latentReport, posteriorMean, eq_div_iff (latent_evidence hμ H X ω n).ne',
    ← integral_const_mul]
  exact integral_congr_ae (he.mono fun x hx => congrArg (· * _) hx.symm)

theorem latent_strict (hg : Continuous g)
    (hb : ∀ᵐ x ∂μ.restrict ProductModel.unitInterval, g x ∈ Icc a b)
    (hs : ¬H.Settles X ω μ g) (n : ℕ) : H.latentReport X ω μ g n ∈ Ioo a b := by
  let F := slice (H.signalLikelihood X n ω)
  have hc : Continuous (H.signalLikelihood X n ω) := continuous_likelihood _ _
  have hp : ∀ x, 0 < F x := slice_positive hc (likelihood_pos _ _)
  have hi : IntegrableOn F ProductModel.unitInterval μ := (continuous_slice hc).integrableOn_Icc
  have hj : IntegrableOn (fun x => g x * F x) ProductModel.unitInterval μ :=
    (hg.mul (continuous_slice hc)).integrableOn_Icc
  have hd := latent_evidence hμ H X ω n
  obtain ⟨hl, hu⟩ := latent_bounds hμ H X ω hg hb n
  constructor
  · refine hl.lt_of_ne fun he => hs (settles_of_constant hμ H X ω (c := a) ?_)
    rw [latentReport, posteriorMean, eq_div_iff hd.ne', ← integral_const_mul] at he
    have hh := (integral_eq_iff_of_ae_le (hi.const_mul a) hj
      (hb.mono fun x hx => mul_le_mul_of_nonneg_right hx.1 (hp x).le)).mp he
    exact hh.mono fun x hx => mul_right_cancel₀ (hp x).ne' hx.symm
  refine hu.lt_of_ne fun he => hs (settles_of_constant hμ H X ω (c := b) ?_)
  rw [latentReport, posteriorMean, div_eq_iff hd.ne', ← integral_const_mul] at he
  have hh := (integral_eq_iff_of_ae_le hj (hi.const_mul b)
    (hb.mono fun x hx => mul_le_mul_of_nonneg_right hx.2 (hp x).le)).mp he
  exact hh.mono fun x hx => mul_right_cancel₀ (hp x).ne' hx

end Rati.SLT.DiscountProbe.ProbePlan
