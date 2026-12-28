/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QuadraticPosterior
import RatiSLTExamples.SpeedSquare
import RatiSLTExamples.ZeroWindow

/-!
# Simultaneous bounds for all speeds on one fair record

For each fixed record the score at any exponent is a scalar multiple
of the same signed sum. On its typical event, apply the two one-dimensional
learning coefficient estimates, uniformly over the speed prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open Rati.Learning MeasureTheory Filter Set ShiftedQuadratic
open scoped Topology ENNReal

private abbrev U := Icc (-1 : ℝ) 1

variable {n : ℕ} {α M : ℝ} (a : Fin n → Bool)

def relative (α x : ℝ) := (family n x).law α a / fair n a

def area (g : ℝ → ℝ) (α : ℝ) := ∫ x in U, g x * relative a α x

def typical (M : ℝ) := score (fun _ : Fin n => 1) 0 a ^ 2 ≤ M * (2 + n)

theorem fair_pos : 0 < fair n a := BinaryRegression.law_pos _ _

theorem continuous_relative : Continuous (fun z : ℝ × ℝ => relative a z.2 z.1) :=
  (family_continuous n a).div_const _

theorem continuous_section (α : ℝ) : Continuous (relative a α) :=
  (continuous_likelihood (batch (decay α) n) a).div_const (fair n a)

theorem score_scale (α : ℝ) :
    score (batch (decay α) n) 0 a = decay α n * score (fun _ => 1) 0 a := by
  simp [score, scoreTerm, batch, Finset.mul_sum]

theorem simultaneous (hm : 0 ≤ M) (h : typical a M) (ha : 0 ≤ α) (hn : 1 ≤ n) :
    LikelihoodBounds U (fun x => x ^ 2) (relative a α)
      (curvature / 2) (1 / 2 + curvature / 2) (M / (2 * curvature) + 8 * curvature)
      (2 + strength (batch (decay α) n)) := by
  have he : score (batch (decay α) n) 0 a ^ 2 ≤ M * (2 + strength (batch (decay α) n)) := by
    rw [score_scale, mul_pow, strength_batch]
    have hi := pow_le_pow_left₀ (abs_nonneg _) (abs_decay_le_one ha hn) 2
    rw [sq_abs, one_pow] at hi
    exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans (by
      nlinarith only [mul_le_mul_of_nonneg_left hi hm])
  intro x hx
  have hl := likelihood_bounds (batch_bounded ha n) (by norm_num : |(0 : ℝ)| ≤ 1) he
    (abs_le.mpr hx)
  have hz : likelihood (batch (decay α) n) a 0 = fair n a :=
    congrArg (fun p : ProbDist (Fin n → Bool) ℝ => p a) (zero_law n α)
  simp only [hz, sub_zero] at hl
  exact hl

/-- The two-sided constants are independent of the speed. -/
theorem area_comparison {g : ℝ → ℝ} {k : ℕ} (hm : 0 ≤ M)
    (hs : Slice g k (curvature / 2) (1 / 2 + curvature / 2)
      (M / (2 * curvature) + 8 * curvature)) :
    ∃ l > (0 : ℝ), ∃ u > (0 : ℝ), ∀ n, 1 ≤ n → ∀ a : Fin n → Bool, typical a M →
      ∀ α, 0 ≤ α → l * width n α ^ k ≤ area a g α ∧ area a g α ≤ u * width n α ^ k := by
  obtain ⟨l, hl, u, hu, h⟩ := hs
  refine ⟨l * (1 / 2) ^ k, by positivity, u, hu, fun n hn a ht α ha => ?_⟩
  have he := h _ (le_add_of_nonneg_right (strength_nonneg _)) _
    (continuous_section a α) (simultaneous a hm ht ha hn)
  rw [mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left (width_comparison hn α k).1 hl.le).trans he.1,
    he.2.trans (mul_le_mul_of_nonneg_left (width_comparison hn α k).2 hu.le)⟩

variable (μ : Measure ℝ) [IsProbabilityMeasure μ] {g : ℝ → ℝ}

private theorem integrable_joint (hg : Measurable g) (hb : ∀ x ∈ U, g x ∈ Icc (0 : ℝ) 1) :
    Integrable (Function.uncurry (fun x α => g x * relative a α x))
      ((volume.restrict U).prod μ) := by
  refine (integrable_const (μ := (volume.restrict U).prod μ) (fair n a)⁻¹).mono'
    ((hg.comp measurable_fst).mul (continuous_relative a).measurable).aestronglyMeasurable ?_
  have he : ∀ᵐ z ∂(volume.restrict U).prod μ, z.1 ∈ U :=
    Measure.quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_Icc)
  filter_upwards [he] with z hz
  let hp := (family n z.1).law z.2
  obtain ⟨hl, hu⟩ := hb _ hz
  have hr : 0 ≤ relative a z.2 z.1 := div_nonneg (hp.nonneg _) (fair_pos a).le
  change ‖g z.1 * relative a z.2 z.1‖ ≤ _
  rw [Real.norm_of_nonneg (mul_nonneg hl hr)]
  refine (mul_le_of_le_one_left hr hu).trans ?_
  rw [relative, div_eq_mul_inv]
  exact mul_le_of_le_one_left (inv_pos.mpr (fair_pos a)).le (hp.le_one _)

theorem integrable_area (hg : Measurable g) (hb : ∀ x ∈ U, g x ∈ Icc (0 : ℝ) 1) :
    Integrable (area a g) μ :=
  (integrable_joint a μ hg hb).integral_prod_right

theorem integrated_area (hg : Measurable g) (hb : ∀ x ∈ U, g x ∈ Icc (0 : ℝ) 1) :
    (∫ α, area a g α ∂μ) = (∫ x in U, g x * record μ n x a) / fair n a := by
  unfold area
  rw [← integral_integral_swap (integrable_joint a μ hg hb)]
  simp_rw [relative, integral_const_mul, integral_div, ← mul_div_assoc]
  rw [integral_div]
  rfl

theorem square_le (x : ℝ) (hx : x ∈ U) : x ^ 2 ∈ Icc (0 : ℝ) 1 :=
  ⟨sq_nonneg _, by simpa using pow_le_pow_left₀ (abs_nonneg x) (abs_le.mpr hx) 2⟩

theorem cost_ratio_of_unit (hg : Measurable g) (hb : ∀ x ∈ U, g x ∈ Icc (0 : ℝ) 1) :
    fullCost μ uniformReward g n a =
      (∫ α, area a g α ∂μ) / (∫ α, area a (fun _ => 1) α ∂μ) := by
  rw [integrated_area a μ hg hb,
    integrated_area a μ (by fun_prop) (fun _ _ => by norm_num),
    div_div_div_cancel_right₀ (fair_pos a).ne']
  simp only [one_mul]
  unfold fullCost LawFamily.posterior PosteriorRisk.report posteriorMean
  rw [setIntegral_univ, setIntegral_univ, uniformReward, ProbabilityTheory.cond,
    integral_smul_measure, integral_smul_measure, smul_eq_mul, smul_eq_mul,
    mul_div_mul_left _ _ (by norm_num [Real.volume_Icc])]
  rfl

theorem cost_ratio :
    fullCost μ uniformReward (fun x => x ^ 2) n a =
      (∫ α, area a (fun x => x ^ 2) α ∂μ) / (∫ α, area a (fun _ => 1) α ∂μ) :=
  cost_ratio_of_unit a μ (by fun_prop) square_le

/-- A pair of constants for the mixture, simultaneously over n and
all records on the same score event. Atoms in the prior are allowed. -/
theorem mixture_comparison {k : ℕ} (ha : ∀ᵐ α ∂μ, 0 ≤ α) (hm : 0 ≤ M)
    (hg : Measurable g) (hb : ∀ x ∈ U, g x ∈ Icc (0 : ℝ) 1)
    (hs : Slice g k (curvature / 2) (1 / 2 + curvature / 2)
      (M / (2 * curvature) + 8 * curvature)) :
    ∃ l > (0 : ℝ), ∃ u > (0 : ℝ), ∀ n, 1 ≤ n → ∀ a : Fin n → Bool, typical a M →
      l * moment μ k n ≤ (∫ α, area a g α ∂μ) ∧
      (∫ α, area a g α ∂μ) ≤ u * moment μ k n := by
  obtain ⟨l, hl, u, hu, h⟩ := area_comparison hm hs
  refine ⟨l, hl, u, hu, fun n hn a ht => ?_⟩
  have hi := integrable_area a μ hg hb
  unfold moment
  rw [← integral_const_mul, ← integral_const_mul]
  exact ⟨integral_mono_ae ((width_integrable μ hn k).const_mul _) hi
    (ha.mono fun α hα => (h n hn a ht α hα).1),
    integral_mono_ae hi ((width_integrable μ hn k).const_mul _)
      (ha.mono fun α hα => (h n hn a ht α hα).2)⟩

end Rati.SLT.DiscountProbe.UnknownSpeed
