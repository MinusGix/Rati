/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.UniformSelection

/-! # How much can bounded information amplify a rare event?

A clock bound limits the posterior odds relative to prior odds,
uniformly in the number of observations. The estimate is used
only on records whose absolute score is at most their strength.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe
open MeasureTheory Filter Set ProductModel ProductModel.Edge ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {r a b c ε : ℝ}
namespace ControlledRecord
variable {z : ControlledRecord r} {T : ℝ} {x y : ℝ}

theorem exponents (hz : z.clock ≤ T) (hx : |x| ≤ 1) :
    score z.d z.u z.actions * (x - z.u) - divergence z.d z.u x ∈ Icc (-(4 * T)) (2 * T) := by
  have hu := z.valid
  have hd := (abs_sub x z.u).trans (show |x| + |z.u| ≤ 2 by linarith only [hx, hu])
  have hs := strength_nonneg z.d
  have hl := mul_le_mul z.linear hd (abs_nonneg _) hs
  rw [← abs_mul, abs_le] at hl
  have h₂ := pow_le_pow_left₀ (abs_nonneg _) hd 2
  rw [sq_abs] at h₂
  have hk := divergence_bounds z.bounded hu hx
  have hp : 0 ≤ divergence z.d z.u x :=
    le_trans (by have := curvature_pos; positivity) hk.1
  unfold clock at hz
  constructor
  · linarith only [hz, hl.1, hk.2, mul_le_mul_of_nonneg_left h₂ hs]
  linarith only [hz, hl.2, hp]

theorem compare (hz : z.clock ≤ T) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    likelihood z.d z.actions x ≤ Real.exp (6 * T) * likelihood z.d z.actions y := by
  have he := likelihood_pos z.d z.actions z.u
  rw [← div_le_div_iff_of_pos_right he, mul_div_assoc, likelihood_ratio, likelihood_ratio,
    ← Real.exp_add, Real.exp_le_exp]
  linarith only [(exponents hz hx).2, (exponents hz hy).1]

theorem compare_density (hz : z.clock ≤ T) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    z.density x ≤ Real.exp (6 * T) * z.density y := by
  have hc := continuous_likelihood z.d z.actions
  unfold density slice
  rw [← integral_const_mul]
  refine setIntegral_mono_on (hc.comp (continuous_const.mul continuous_id)).integrableOn_Icc
    (continuous_const.mul (hc.comp (continuous_const.mul continuous_id))).integrableOn_Icc
    measurableSet_Icc ?_
  intro v hv
  apply compare hz
  · rw [abs_mul]
    exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hv)).trans hx
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hv)).trans hy

theorem continuous (z : ControlledRecord r) : Continuous z.density :=
  continuous_slice (continuous_likelihood _ _)

theorem positive (z : ControlledRecord r) (x : ℝ) : 0 < z.density x :=
  slice_positive (continuous_likelihood _ _) (likelihood_pos _ _) _

variable [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
include hμ

theorem evidence (z : ControlledRecord r) :
    0 < ∫ x in ProductModel.unitInterval, z.density x ∂μ := by
  rw [setIntegral_pos_iff_support_of_nonneg_ae
    (ae_of_all _ fun x => (z.positive x).le) z.continuous.integrableOn_Icc]
  have he : Function.support z.density = univ :=
    Set.eq_univ_of_forall fun x => (z.positive x).ne'
  simpa only [he, univ_inter, pos_iff_ne_zero] using hμ

theorem amplification (hz : z.clock ≤ T) (s : Set ℝ) :
    z.mass μ s ≤ (μ.restrict ProductModel.unitInterval).real s *
      (Real.exp (6 * T) / μ.real ProductModel.unitInterval) := by
  let U := ProductModel.unitInterval
  let ν := μ.restrict U
  let I := ∫ x in U, z.density x ∂μ
  have hu : 0 < μ.real U := ENNReal.toReal_pos hμ (measure_ne_top _ _)
  have hi : Integrable z.density ν := z.continuous.integrableOn_Icc
  have hd : ∀ᵐ x ∂ν, z.density x ≤ Real.exp (6 * T) * I / μ.real U := by
    filter_upwards [ae_restrict_mem (measurableSet_Icc (a := (-1 : ℝ)) (b := 1))] with x hx
    apply (le_div_iff₀ hu).mpr
    have hh : (∫ _ in U, z.density x ∂μ) ≤
        (∫ y in U, Real.exp (6 * T) * z.density y ∂μ) :=
      setIntegral_mono_on (integrable_const _) (hi.const_mul _) measurableSet_Icc
        (fun _ hy => compare_density hz (abs_le.mpr hx) (abs_le.mpr hy))
    rwa [setIntegral_const, smul_eq_mul, mul_comm, integral_const_mul] at hh
  have hb := integral_mono_ae (hi.integrableOn (s := s))
    (integrable_const _) (ae_restrict_of_ae hd)
  rw [setIntegral_const, smul_eq_mul] at hb
  rw [mass, div_le_iff₀ (evidence hμ z)]
  exact hb.trans_eq (by dsimp only [I, ν, U]; ring)

theorem small_tail (h₀ : μ (ProductModel.unitInterval ∩ edge (priorRadius μ)) = 0) :
    Tendsto (fun b => (μ.restrict ProductModel.unitInterval).real (outside b))
      (𝓝[<] (priorRadius μ)) (𝓝 0) := by
  let ν := μ.restrict ProductModel.unitInterval
  have hn : ∀ᵐ x ∂ν, x ∉ edge (priorRadius μ) := by
    rw [ae_iff]
    simpa only [not_not, ofPred_mem_eq, ν, Measure.restrict_apply (edge_measurable _),
      inter_comm] using h₀
  have hl : ∀ᵐ x ∂ν, |x| < priorRadius μ := by
    filter_upwards [(reward_compact hμ).ae_le continuous_abs, hn] with x hx he
    exact hx.lt_of_ne he
  have ht : Tendsto (fun b => ∫ x, (outside b).indicator (1 : ℝ → ℝ) x ∂ν)
      (𝓝[<] (priorRadius μ)) (𝓝 (∫ _ : ℝ, (0 : ℝ) ∂ν)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => 1)
      (Eventually.of_forall fun b => (measurable_const.indicator
        (outside_measurable b)).aestronglyMeasurable) ?_ (integrable_const _) ?_
    · refine Eventually.of_forall fun b => ae_of_all _ fun x => ?_
      by_cases hx : x ∈ outside b <;> simp [hx]
    filter_upwards [hl] with x hx
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [Ioo_mem_nhdsLT hx] with b hb
    exact (indicator_of_notMem (show x ∉ outside b from hb.1.not_gt) _).symm
  simpa only [integral_indicator_one (outside_measurable _), integral_zero, ν] using ht

theorem uniform_high (h₀ : μ (ProductModel.unitInterval ∩ edge (priorRadius μ)) = 0)
    (T : ℝ) (he : 0 < ε) :
    ∀ᶠ b in 𝓝[<] (priorRadius μ), ∀ z : ControlledRecord (priorRadius μ), z.clock ≤ T →
      z.mass μ (outside b) < ε := by
  have ht := (small_tail hμ h₀).mul_const (Real.exp (6 * T) / μ.real ProductModel.unitInterval)
  rw [zero_mul] at ht
  filter_upwards [ht.eventually (gt_mem_nhds he)] with b hb z hz
  exact (amplification hμ hz _).trans_lt hb

end ControlledRecord
end Rati.SLT.DiscountProbe
