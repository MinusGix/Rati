/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductAtom
import RatiSLTExamples.ProductRecovery
import RatiSLTExamples.AtomicReward

/-! # Direct-model posterior probability against a zero-reward atom

The three-model representation uses normalized uniform measures. The
square representation gives the prior atom mass one and therefore needs
a density of 1/(4r) for the direct alternatives when the odds are r to one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Atom
open Rati.Learning SingularLearningTheory MeasureTheory Filter ProbeRates Asymptotics
open scoped Topology ENNReal

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → Bool} {D : Design} {ρ r : ℝ}
  {F : ℝ → ℝ}

def alternative : W → ℝ := ({0}ᶜ : Set W).indicator 1

theorem alternative_measurable : Measurable alternative :=
  measurable_const.indicator (measurableSet_singleton _).compl

theorem alternative_mem (w : W) : 0 ≤ alternative w ∧ alternative w ≤ 1 := by
  by_cases h : w = 0 <;> simp [alternative, h]

theorem alternative_weight : weightedPrior volume alternative = (volume : Measure W) := by
  unfold weightedPrior
  refine (withDensity_congr_ae (g := 1) ?_).trans withDensity_one
  filter_upwards [volume.ae_ne (0 : W)] with w hw
  simp [alternative, hw]

theorem box_direct (hF : Continuous F) (g : ℝ → ℝ) (hg : Continuous g) :
    (∫ w in box, g (w 0) * F (w 0)) = 4 * ProductModel.direct F g := by
  rw [(box_integrals (fun x _ => g x * F x) (by unfold Function.uncurry; fun_prop)).1]
  simp only [setIntegral_const, smul_eq_mul, Real.volume_real_Icc, ProductModel.direct,
    ProductModel.unitInterval, integral_const_mul]
  norm_num
  simp_rw [mul_left_comm (g _) (2 : ℝ), integral_const_mul]
  ring

theorem direct_square (hF : Continuous F) :
    posteriorMean volume box (fun w => w 0 ^ 2) (fun w => F (w 0)) = ProductModel.directCost F := by
  have he := box_direct hF 1 continuous_const
  simp only [Pi.one_apply, one_mul] at he
  rw [posteriorMean, box_direct hF (fun x => x ^ 2) (by fun_prop), he, ProductModel.directCost,
    mul_div_mul_left _ _ (by norm_num : (4 : ℝ) ≠ 0)]

private theorem posterior_eq {g : W → ℝ} (hF : Continuous F) (hr : 0 < r)
    (hg : Measurable g) (hn : ∀ w ∈ box, 0 ≤ g w) (hz : g 0 = 0) :
    posteriorMean (mixed (4 * r)⁻¹) box g (fun w => F (w 0)) =
      (∫ w in box, F (w 0) ∂weightedPrior volume g) / 4 /
        (r * F 0 + ProductModel.direct F 1) := by
  let q := ENNReal.ofReal (4 * r)⁻¹
  have hint : IntegrableOn (fun w : W => F (w 0)) box volume :=
    (hF.comp (continuous_apply 0)).continuousOn.integrableOn_compact
      (isCompact_univ_pi fun _ => isCompact_Icc)
  have hi : IntegrableOn (fun w : W => F (w 0)) box (q • volume) := by
    rw [IntegrableOn, Measure.restrict_smul]
    exact hint.smul_measure ENNReal.ofReal_ne_top
  have he := box_direct hF 1 continuous_const
  simp only [Pi.one_apply, one_mul] at he
  have hw : (0 : W) ∈ box := by intro i _; norm_num
  rw [posteriorMean_eq_ratio box_measurable hg hn, mixed, Spike.weighted_add _ hg hz,
    Measure.restrict_add, Measure.restrict_eq_self_of_ae_mem
      (μ := Measure.dirac (0 : W)) (s := box) (by simpa using hw),
    integral_add_measure (integrable_dirac (by finiteness)) hi, integral_dirac, weightedPrior,
    withDensity_smul_measure, Measure.restrict_smul, Measure.restrict_smul,
    integral_smul_measure, integral_smul_measure, ENNReal.toReal_ofReal (by positivity),
    smul_eq_mul, smul_eq_mul, he, weightedPrior]
  rw [Pi.zero_apply, show F 0 + (4 * r)⁻¹ * (4 * ProductModel.direct F 1) =
    r⁻¹ * (r * F 0 + ProductModel.direct F 1) by field_simp,
    show (4 * r)⁻¹ = r⁻¹ * 4⁻¹ by ring, mul_assoc, mul_div_mul_left _ _
    (inv_ne_zero hr.ne'), ← div_eq_inv_mul]

theorem slab_eq (hF : Continuous F) (hr : 0 < r) :
    ProductModel.slab r F =
      posteriorMean (mixed (4 * r)⁻¹) box alternative (fun w => F (w 0)) := by
  have he := box_direct hF 1 continuous_const
  simp only [Pi.one_apply, one_mul] at he
  rw [posterior_eq hF hr alternative_measurable (fun w _ => (alternative_mem w).1)
      (by simp [alternative]), alternative_weight, he, mul_div_cancel_left₀ _ (by norm_num)]
  rfl

theorem without_latent_eq (hF : Continuous F) (hr : 0 < r) :
    ProductModel.withNull r 0 F =
      posteriorMean (mixed (4 * r)⁻¹) box (fun w => w 0 ^ 2) (fun w => F (w 0)) := by
  have he : (∫ w in box, F (w 0) ∂weightedPrior volume (fun w : W => w 0 ^ 2)) =
      4 * ProductModel.direct F (fun x => x ^ 2) := by
    rw [weightedPrior, setIntegral_withDensity_eq_setIntegral_toReal_smul
      (f := fun w : W => ENNReal.ofReal (w 0 ^ 2)) (by fun_prop)
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ box_measurable]
    simp only [ENNReal.toReal_ofReal (sq_nonneg _), smul_eq_mul]
    exact box_direct hF (fun x => x ^ 2) (by fun_prop)
  rw [posterior_eq hF hr (by fun_prop) (fun _ _ => sq_nonneg _) (by simp),
    he, mul_div_cancel_left₀ _ (by norm_num)]
  simp only [ProductModel.withNull, ProductModel.mixture, Pi.one_apply, zero_mul, add_zero]

end Rati.SLT.DiscountProbe.Atom
