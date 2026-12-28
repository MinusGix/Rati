/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryMixture
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

/-!
# Finite energy keeps a mixture visible under fair data

Reflect each half log odds v to -v. The geometric mean of the two
likelihood ratios is independent of the record and has a positive
lower bound for any square-summable sequence. The reflected mixture
has finite limiting evidence almost surely, so the original mixture
has positive limiting evidence if any positive mass has finite energy.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open MeasureTheory SingularLearningTheory Filter DiscountProbe Finset
open scoped Topology

def floorWeight (u : ℕ → ℝ) :=
  ⨅ n : ℕ, Real.exp (-(∑ i ∈ range n, u i ^ 2) / 2)

theorem floor_le (u : ℕ → ℝ) (n : ℕ) :
    floorWeight u ≤ Real.exp (-(∑ i ∈ range n, u i ^ 2) / 2) :=
  ciInf_le (by exact ⟨0, by rintro _ ⟨k, rfl⟩; exact (Real.exp_pos _).le⟩) n

theorem floor_mem (u : ℕ → ℝ) : floorWeight u ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨le_ciInf fun _ => (Real.exp_pos _).le, by simpa using floor_le u 0⟩

theorem floor_pos {u : ℕ → ℝ} (hs : Summable fun i => u i ^ 2) : 0 < floorWeight u := by
  refine (Real.exp_pos ((-(∑' i, u i ^ 2)) / 2)).trans_le (le_ciInf fun n => ?_)
  apply Real.exp_le_exp.mpr
  linarith only [hs.sum_le_tsum (range n) (fun _ _ => sq_nonneg _)]

theorem floor_measurable : Measurable floorWeight := by
  unfold floorWeight
  exact Measurable.iInf fun n => by fun_prop

private theorem choice_reflection (u : ℝ) (b : Bool) :
    Real.exp (-(u ^ 2) / 2) ^ 2 ≤ (2 * choice u b) * (2 * choice (-u) b) := by
  have he (x : ℝ) : 2 * choice x b = Real.exp (sign b * x) / Real.cosh x := by
    simp [choice, sign, Real.cosh_eq]
    field_simp
  rw [he, he, Real.cosh_neg, div_mul_div_comm, ← Real.exp_add, mul_neg, add_neg_cancel,
    Real.exp_zero, one_div, ← sq, ← inv_pow, neg_div, Real.exp_neg]
  exact pow_le_pow_left₀ (by positivity)
    ((inv_le_inv₀ (Real.exp_pos _) (Real.cosh_pos _)).mpr (Real.cosh_le_exp_half_sq _)) 2

variable {W : Type*} {v : W → ℕ → ℝ} {g : W → ℝ}

theorem finite_reflection (v : W → ℕ → ℝ) (n : ℕ) (w : W) (a : Row n) :
    Real.exp (-(∑ i ∈ range n, v w i ^ 2) / 2) ^ 2 ≤
      (2 ^ n * model v n w a) * (2 ^ n * model (-v) n w a) := by
  have he : Real.exp (-(∑ i ∈ range n, v w i ^ 2) / 2) =
      ∏ i : Fin n, Real.exp (-(v w i ^ 2) / 2) := by
    rw [← Real.exp_sum, ← sum_div, sum_neg_distrib,
      ← Fin.sum_univ_eq_sum_range (fun i => v w i ^ 2)]
  have hu (f : W → ℕ → ℝ) : 2 ^ n * model f n w a =
      ∏ i : Fin n, (2 * choice (f w i) (a i)) := by
    rw [prod_mul_distrib, prod_const, card_univ, Fintype.card_fin]
    rfl
  rw [he, hu, hu, ← prod_mul_distrib, ← prod_pow]
  exact prod_le_prod₀ (fun _ _ => sq_nonneg _) fun i _ => choice_reflection _ _

theorem reflection (v : W → ℕ → ℝ) (n : ℕ) (w : W) (a : Row n) :
    floorWeight (v w) ^ 2 ≤ (2 ^ n * model v n w a) * (2 ^ n * model (-v) n w a) := by
  refine (pow_le_pow_left₀ (floor_mem _).1 (floor_le (v w) n) 2).trans (finite_reflection v n w a)

theorem pair_lower {b x y t : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (he : b ^ 2 ≤ x * y) :
    2 * t * b ≤ x + t ^ 2 * y := by
  have hh : (2 * t * b) ^ 2 ≤ (x + t ^ 2 * y) ^ 2 := by
    linarith only [sq_nonneg (x - t ^ 2 * y), mul_le_mul_of_nonneg_left he (sq_nonneg t)]
  exact le_of_sq_le_sq hh (by positivity)

variable [MeasurableSpace W] {μ : Measure W}

theorem floor_integrable (hv : Measurable v) (hg : Integrable g μ) :
    Integrable (fun w => g w * floorWeight (v w)) μ := by
  refine hg.mono (hg.aestronglyMeasurable.mul (floor_measurable.comp hv).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [norm_mul, Real.norm_of_nonneg (floor_mem _).1]
  exact mul_le_of_le_one_right (norm_nonneg _) (floor_mem _).2

theorem integrate_reflection (hv : Measurable v) (hg : Integrable g μ) (h₀ : 0 ≤ g)
    (n : ℕ) (a : Row n) (t : ℝ) {F : W → ℝ} (hi : Integrable (fun w => g w * F w) μ)
    (hF : ∀ w, F w ^ 2 ≤ (2 ^ n * model v n w a) * (2 ^ n * model (-v) n w a)) :
    2 * t * (∫ w, g w * F w ∂μ) ≤
      relative (weight μ v g) n a + t ^ 2 * relative (weight μ (-v) g) n a := by
  rw [relative_eq, relative_eq, ← integral_const_mul, ← integral_const_mul,
    ← integral_add ((weighted_integrable hv hg n a).const_mul _)
      (((weighted_integrable hv.neg hg n a).const_mul _).const_mul _)]
  refine integral_mono (hi.const_mul _)
    (((weighted_integrable hv hg n a).const_mul _).add
      (((weighted_integrable hv.neg hg n a).const_mul _).const_mul _)) (fun w => ?_)
  have he := pair_lower (t := t)
    (mul_nonneg (by positivity) ((model _ _ _).nonneg _))
    (mul_nonneg (by positivity) ((model _ _ _).nonneg _)) (hF w)
  linarith only [mul_le_mul_of_nonneg_left he (h₀ w)]

theorem mixture_reflection (hv : Measurable v) (hg : Integrable g μ) (h₀ : 0 ≤ g)
    (n : ℕ) (a : Row n) (t : ℝ) :
    2 * t * (∫ w, g w * floorWeight (v w) ∂μ) ≤
      relative (weight μ v g) n a + t ^ 2 * relative (weight μ (-v) g) n a :=
  integrate_reflection hv hg h₀ n a t (floor_integrable hv hg) (fun w => reflection v n w a)

/-- The reflected prior need not be part of the learner's model. -/
theorem ae_positive_limit {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ℕ → Ω → Bool}
    (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    (hv : Measurable v) (hg : Integrable g μ) (h₀ : 0 ≤ g)
    (hs : 0 < μ {w | 0 < g w ∧ Summable (fun i => v w i ^ 2)}) :
    ∀ᵐ ω ∂P, ∃ c > (0 : ℝ),
      Tendsto (fun n => relative (weight μ v g) n (history X n ω)) atTop (𝓝 c) := by
  let b := ∫ w, g w * floorWeight (v w) ∂μ
  have hb : 0 < b := by
    rw [show b = _ from rfl, integral_pos_iff_support_of_nonneg
      (fun w => mul_nonneg (h₀ w) (floor_mem _).1) (floor_integrable hv hg)]
    exact hs.trans_le (measure_mono fun w hw => (mul_pos hw.1 (floor_pos hw.2)).ne')
  filter_upwards [ae_weight_limit hiid hv hg h₀,
    ae_weight_limit hiid hv.neg hg h₀] with ω h h'
  obtain ⟨c, hc, ht⟩ := h
  obtain ⟨d, hd, ht'⟩ := h'
  refine ⟨c, ?_, ht⟩
  let t := b / (d + 1)
  have he : 2 * t * b ≤ c + t ^ 2 * d :=
    ge_of_tendsto (ht.add (ht'.const_mul (t ^ 2)))
      (Eventually.of_forall fun n => mixture_reflection hv hg h₀ n _ t)
  have htp : 0 < t := by unfold t; positivity
  have heq : t * (d+1) = b := div_mul_cancel₀ _ (by positivity)
  linarith only [he, congrArg (t * ·) heq, mul_pos htp hb, sq_pos_of_pos htp]

end Rati.SLT.BinaryEvidence
