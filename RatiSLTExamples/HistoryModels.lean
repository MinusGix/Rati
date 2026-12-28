/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProductOdds
import RatiSLTExamples.HistoryRates

/-!
# Model comparison on the same history

Use the same hidden speed law in the direct and latent experiments.
The Bayes factor compares correctly normalized prior predictives. All
statements here are exact on individual records. The two dimensional
parameter and its speed can be integrated out in either order.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open MeasureTheory Set Filter BinaryEvidence ProbeRates
open scoped ENNReal

variable {n : ℕ} {ν : Measure ℝ}

def recordLikelihood (a : Row n) (α x : ℝ) := experiment n (x,α) a

def bayesFactor (ν : Measure ℝ) (n : ℕ) (a : Row n) :=
  ProductModel.factor (blend ν a)

def modelProb (ν : Measure ℝ) (ρ : ℝ) (n : ℕ) (a : Row n) :=
  ProductModel.directProb ρ (blend ν a)

def averaged (ν : Measure ℝ) (ρ : ℝ) (n : ℕ) (a : Row n) :=
  ProductModel.rewardCost ρ 2 (blend ν a)

theorem record_continuous (a : Row n) (α : ℝ) : Continuous (recordLikelihood a α) :=
  (continuous_experiment n a).comp (continuous_id'.prodMk continuous_const)

theorem latent_integral {F g : ℝ → ℝ} (hF : Continuous F) (hg : Continuous g) :
    ProductModel.latent F g = (∫ w in box, g (w 0) * F (w 0 * w 1)) / 4 := by
  rw [(box_integrals (fun x y => g x * F (x*y)) (by unfold Function.uncurry; fun_prop)).1]
  simp only [ProductModel.latent, ScaleIdentity.slice, integral_const_mul]

variable [IsProbabilityMeasure ν] (hs : ∀ᵐ α ∂ν, α ∈ speeds)

theorem averaged_is_probability (ν : Measure ℝ) [IsProbabilityMeasure ν] (a : Row n) :
    averaged ν 2 n a = modelProb ν 2 n a :=
  ProductModel.matched (by norm_num) (continuous_blend ν a)

theorem fullLikelihood_pos (a : Row n) (x : ℝ) : 0 < fullLikelihood ν a x := by
  have hi : Integrable (fun α => experiment n (x,α) a) ν := by
    refine (integrable_const (1 : ℝ)).mono'
      ((continuous_experiment n a).comp
        (continuous_const.prodMk continuous_id')).aestronglyMeasurable
      (Eventually.of_forall fun α => ?_)
    rw [Real.norm_of_nonneg ((experiment _ _).nonneg _)]
    exact (experiment _ _).le_one _
  rw [fullLikelihood, integral_pos_iff_support_of_nonneg
    (fun _ => (experiment _ _).nonneg _) hi]
  have he : Function.support (fun α => experiment n (x,α) a) = univ :=
    eq_univ_of_forall fun _ => (BinaryRegression.law_pos _ _).ne'
  rw [he, measure_univ]
  exact zero_lt_one

include hs

theorem blend_pos (a : Row n) (x : ℝ) : 0 < blend ν a x := by
  rw [← fullLikelihood_eq hs]
  exact fullLikelihood_pos a x

theorem direct_model (a : Row n) : fullDirect ν n a = ProductModel.directCost (blend ν a) := by
  rw [fullDirect, jointCost_eq hs isCompact_Icc.measure_lt_top.ne measurable_id square_integrable,
    ProductModel.directCost_eq]
  rfl

theorem latent_model (a : Row n) : fullLatent ν n a = ProductModel.latentCost (blend ν a) := by
  rw [fullLatent, jointCost_eq hs box_finite (by fun_prop) box_integrable,
    ProductModel.latentCost, latent_integral (continuous_blend ν a) (by fun_prop),
    latent_integral (continuous_blend ν a) (by exact continuous_const),
    div_div_div_cancel_right₀ (by norm_num : (4 : ℝ) ≠ 0)]
  simp only [Pi.one_apply, one_mul, mixedCost, posteriorMean]

theorem model_identity (a : Row n) :
    2 * bayesFactor ν n a * fullLatent ν n a = 1 - fullDirect ν n a := by
  rw [direct_model hs, latent_model hs]
  exact ProductModel.factor_identity (continuous_blend ν a) (blend_pos hs a)

theorem normal_costs (a : Row n) :
    0 < bayesFactor ν n a ∧ fullDirect ν n a ∈ Ico (0 : ℝ) 1 ∧
      fullLatent ν n a ∈ Ioo (0 : ℝ) 1 := by
  rw [direct_model hs, latent_model hs]
  have hc := continuous_blend ν a
  have hp := blend_pos hs a
  exact ⟨ProductModel.factor_pos hc hp, ⟨ProductModel.directCost_nonneg
    (fun _ => (hp _).le), ProductModel.directCost_lt_one hc hp⟩,
    ProductModel.latentCost_pos hc hp, ProductModel.latentCost_lt_one hc hp⟩

theorem probability_formula (ρ : ℝ) (a : Row n) :
    modelProb ν ρ n a = 1 / (1 + ρ * bayesFactor ν n a) :=
  ProductModel.prob_factor (continuous_blend ν a) (blend_pos hs a) _

theorem averaging_formula (ρ : ℝ) (a : Row n) :
    averaged ν ρ n a = modelProb ν ρ n a * (fullDirect ν n a + ρ / 2 * (1 - fullDirect ν n a)) := by
  rw [direct_model hs]
  exact ProductModel.average_eq (continuous_blend ν a) (blend_pos hs a) _

end Rati.SLT.DiscountProbe.Ages
