/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.HistoryModels
import RatiSLTExamples.HistoryEnvelope

/-!
# Integrating the single-speed comparisons

The weighting measure in the Bayes factor is the direct model's
posterior on speed. This explains why an endpoint gap under that
posterior controls the error in model selection.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Filter Set BinaryEvidence ProbeRates
open scoped ENNReal

variable {n : ℕ} {ν : Measure ℝ} [IsProbabilityMeasure ν]
  {U : Type*} [MeasurableSpace U] {μ : Measure U} {S : Set U} {f : U → ℝ}

def sliceDirect (a : Row n) (α : ℝ) := ProductModel.direct (recordLikelihood a α) 1

def sliceLatent (a : Row n) (α : ℝ) := ProductModel.latent (recordLikelihood a α) 1

def directGap (ν : Measure ℝ) (b : ℝ) :=
  gapMoment volume ProductModel.unitInterval id ν b 1

theorem integrable_joint (hμ : μ S ≠ ⊤) (hf : Measurable f) (a : Row n) :
    Integrable (fun z : U × ℝ => recordLikelihood a z.2 (f z.1)) ((μ.restrict S).prod ν) := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  exact (integrable_const (1 : ℝ)).mono' ((continuous_experiment n a).measurable.comp
    ((hf.comp measurable_fst).prodMk measurable_snd)).aestronglyMeasurable
    (Eventually.of_forall fun z => (Real.norm_of_nonneg ((experiment _ _).nonneg _)).le.trans
      ((experiment _ _).le_one _))

variable (hs : ∀ᵐ α ∂ν, α ∈ speeds)

include hs

private theorem blend_swap (hμ : μ S ≠ ⊤) (hf : Measurable f) (a : Row n) :
    (∫ w in S, blend ν a (f w) ∂μ) =
      (∫ α, ∫ w in S, recordLikelihood a α (f w) ∂μ ∂ν) ∧
      Integrable (fun α => ∫ w in S, recordLikelihood a α (f w) ∂μ) ν := by
  have : IsFiniteMeasure (μ.restrict S) := isFiniteMeasure_restrict.mpr hμ
  have hi := integrable_joint (ν := ν) hμ hf a
  simp only [blend, Measure.restrict_eq_self_of_ae_mem hs]
  exact ⟨(integral_prod _ hi).symm.trans (integral_prod_symm _ hi), hi.integral_prod_right⟩

theorem direct_swap (a : Row n) :
    ProductModel.direct (blend ν a) 1 = (∫ α, sliceDirect a α ∂ν) ∧
      Integrable (sliceDirect a) ν := by
  have h := blend_swap hs (μ := volume) (S := ProductModel.unitInterval)
    isCompact_Icc.measure_lt_top.ne measurable_id a
  unfold sliceDirect
  simp only [ProductModel.direct, Pi.one_apply, one_mul, integral_div]
  exact ⟨congrArg (· / 2) h.1, h.2.div_const _⟩

theorem latent_swap (a : Row n) :
    ProductModel.latent (blend ν a) 1 = (∫ α, sliceLatent a α ∂ν) ∧
      Integrable (sliceLatent a) ν := by
  have h := blend_swap hs box_finite (f := fun w : W => w 0 * w 1) (by fun_prop) a
  have he : sliceLatent a = fun α => (∫ w in box, recordLikelihood a α (w 0 * w 1)) / 4 := by
    ext α
    simp only [sliceLatent, latent_integral (record_continuous a α) (g := 1) continuous_const,
      Pi.one_apply, one_mul]
  rw [he, latent_integral (continuous_blend ν a) (g := 1) continuous_const]
  simp only [Pi.one_apply, one_mul, integral_div]
  exact ⟨congrArg (· / 4) h.1, h.2.div_const _⟩

theorem gap_swap {b : ℝ} (hb : b ≤ 1 / 2) (a : Row n) :
    (∫ α, UnknownSpeed.speedGap b α * sliceDirect a α ∂ν) =
      directGap ν b n a * ProductModel.direct (blend ν a) 1 ∧
      Integrable (fun α => UnknownSpeed.speedGap b α * sliceDirect a α) ν := by
  let G := UnknownSpeed.speedGap b
  let U := ProductModel.unitInterval
  let F (z : ℝ × ℝ) := recordLikelihood a z.2 z.1
  have hi : Integrable F ((volume.restrict U).prod ν) :=
    integrable_joint (f := id) isCompact_Icc.measure_lt_top.ne measurable_id a
  have hg : Measurable G := by unfold G UnknownSpeed.speedGap; fun_prop
  have hj : Integrable (fun z => G z.2 * F z) ((volume.restrict U).prod ν) := by
    refine hi.mono ((hg.comp measurable_snd).aestronglyMeasurable.mul hi.1) ?_
    filter_upwards [Measure.quasiMeasurePreserving_snd.ae hs] with z hz
    rw [norm_mul, Real.norm_of_nonneg (show 0 ≤ G z.2 from le_max_right _ _)]
    exact mul_le_of_le_one_left (norm_nonneg _) (gap_le_one hb hz.1)
  have he (α : ℝ) : sliceDirect a α = (∫ x in U, F (x,α)) / 2 := by
    simp only [sliceDirect, ProductModel.direct, Pi.one_apply, one_mul, F, U]
  have hd : (∫ z, F z ∂(volume.restrict U).prod ν) =
      2 * ProductModel.direct (blend ν a) 1 := by
    rw [integral_prod_symm _ hi, (direct_swap hs a).1]
    simp_rw [he, integral_div]
    ring
  have hp : 0 < ∫ z, F z ∂(volume.restrict U).prod ν := hd.symm ▸
    mul_pos (by norm_num) (ProductModel.direct_pos (continuous_blend ν a) (blend_pos hs a))
  have hc : directGap ν b n a = (∫ z, G z.2 * F z ∂(volume.restrict U).prod ν) /
      (∫ z, F z ∂(volume.restrict U).prod ν) := by
    simp only [directGap, gapMoment, cost, Real.rpow_one, posteriorMean, setIntegral_univ]
    rfl
  have hx : (fun α => G α * sliceDirect a α) =
      fun α => (∫ x in U, G α * F (x, α)) / 2 := by
    ext α
    rw [he, integral_const_mul, mul_div_assoc]
  change (∫ α, G α * sliceDirect a α ∂ν) = _ ∧ Integrable (fun α => G α * sliceDirect a α) ν
  rw [hx, integral_div, ← integral_prod_symm _ hj, hc]
  refine ⟨?_, hj.integral_prod_right.div_const _⟩
  rw [hd] at hp ⊢
  have hu := ProductModel.direct_pos (continuous_blend ν a) (blend_pos hs a)
  field_simp

end Rati.SLT.DiscountProbe.Ages
