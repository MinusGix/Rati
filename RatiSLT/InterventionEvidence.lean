/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InterventionPosterior
import RatiSLT.InterventionMeanScale

/-!
# Changing measure in an expected posterior

The density of a posterior draw after averaging over a fair record is
the mean reciprocal evidence under the law at the proposed draw. Evidence
here is measured relative to the fair law, with unnormalized volume prior.
The score has one projection along the loading and one along the residual.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Intervention

open Rati.Learning BinaryRegression ShiftedQuadratic MeasureTheory Set

variable {ι : Type*} [Fintype ι] [DecidableEq ι] (D : Intervention ι)

/-- Likelihood relative to the fair record law. -/
def relative (a : ι → Bool) (w : ℝ × ℝ) := (law 0 a)⁻¹ * D.experiment w a

def normalizer (a : ι → Bool) := ∫ w in square, D.relative a w

/-- Density with respect to area, averaged over the actual data law at zero. -/
def density (w : ℝ × ℝ) := (D.experiment w).expect fun a => (D.normalizer a)⁻¹

theorem relative_pos (a : ι → Bool) (w : ℝ × ℝ) : 0 < D.relative a w :=
  mul_pos (inv_pos.mpr (law_pos _ _)) (law_pos _ _)

theorem continuous_relative (a : ι → Bool) : Continuous (D.relative a) :=
  continuous_const.mul (D.continuous_experiment a)

theorem volume_square : volume square = 4 := by
  rw [square, Measure.volume_eq_prod, Measure.prod_prod, Real.volume_Icc]
  norm_num

theorem normalizer_pos (a : ι → Bool) : 0 < D.normalizer a := by
  rw [normalizer, integral_pos_iff_support_of_nonneg (fun _ => (D.relative_pos a _).le)
    ((D.continuous_relative a).continuousOn.integrableOn_compact compact_square)]
  have hs : Function.support (D.relative a) = univ :=
    eq_univ_of_forall fun _ => (D.relative_pos _ _).ne'
  rw [hs, Measure.restrict_apply_univ, volume_square]
  norm_num

theorem density_nonneg (w : ℝ × ℝ) : 0 ≤ D.density w :=
  Finset.sum_nonneg fun a _ => mul_nonneg ((D.experiment w).nonneg _)
    (inv_nonneg.mpr (D.normalizer_pos a).le)

theorem continuous_density : Continuous D.density :=
  continuous_finsetSum _ fun a _ => (D.continuous_experiment a).mul continuous_const

/-- A change of measure useful even when rare records dominate the mean. -/
theorem integrate_density {g : ℝ × ℝ → ℝ} (hg : Continuous g) :
    (∫ w in square, g w * D.density w) =
      (law 0).expect (fun a => posteriorMean volume square g (D.relative a)) := by
  have hi (a : ι → Bool) (_ : a ∈ Finset.univ) : IntegrableOn
      (fun w => g w * (D.experiment w a * (D.normalizer a)⁻¹)) square :=
    (hg.mul ((D.continuous_experiment a).mul (continuous_const
      (y := (D.normalizer a)⁻¹)))).continuousOn.integrableOn_compact (μ := volume) compact_square
  simp only [density, ProbDist.expect, Finset.mul_sum]
  rw [integral_finsetSum _ hi]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [posteriorMean]
  change _ = law 0 a * ((∫ w in square, g w * ((law 0 a)⁻¹ * D.experiment w a)) /
    D.normalizer a)
  simp_rw [mul_left_comm (g _) (law 0 a)⁻¹, ← mul_assoc (g _) (D.experiment _ a)]
  rw [integral_mul_const, integral_const_mul, ← mul_div_assoc, mul_inv_cancel_left₀
    (law_pos _ _).ne', div_eq_mul_inv]

theorem expectedCost_eq : D.expectedCost = ∫ w in square, w.1 ^ 2 * D.density w := by
  rw [integrate_density D (by fun_prop), expectedCost]
  refine ProbDist.expect_congr _ fun a => ?_
  exact (posteriorMean_scale (inv_ne_zero (law_pos _ a).ne')).symm

/-- The two scores, taken at the fair signal. -/
def directScore (a : ι → Bool) := projection 0 D.residual a

def biasScore (a : ι → Bool) := projection 0 D.loading a

omit [DecidableEq ι] in
theorem noise_eq (a : ι → Bool) :
    D.diagonal.noise 0 a = D.directScore a ^ 2 / D.rewardScale +
      D.biasScore a ^ 2 / D.biasScale := by
  simp [DiagonalBound.noise, diagonal, columns, directScore, biasScore, Fin.sum_univ_two]

theorem log_relative (a : ι → Bool) (w : ℝ × ℝ) :
    Real.log (D.relative a w) =
      (D.directScore a + (w.2 + D.slope) * D.biasScore a) * w.1 -
      klDiv (law 0) (D.experiment w) := by
  rw [relative, experiment, ← div_eq_inv_mul, Real.log_div (law_pos _ _).ne' (law_pos _ _).ne',
    BinaryRegression.log_ratio, sub_zero, ← predict_coeff, projection_predict]
  simp [coeff, columns, directScore, biasScore, Fin.sum_univ_two]
  ring

theorem relative_bounds (a : ι → Bool) {w : ℝ × ℝ} (hw : w ∈ square) :
    let s := (D.directScore a + (w.2 + D.slope) * D.biasScore a) * w.1
    Real.exp (s - D.energyAt w / 2) ≤ D.relative a w ∧
    D.relative a w ≤ Real.exp (s + 4 * curvature - curvature * D.energyAt w) := by
  obtain ⟨hx, hy⟩ := square_mem.mp hw
  obtain ⟨hl, hu⟩ := kl_bounds (u := 0) (by simp) (D.logits_bound hx hy)
  rw [sub_zero] at hl hu
  have hz : D.energyAt w ≤ strength (D.logits w.1 w.2) + 4 := by
    have h : |w.1 * w.2| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_right (abs_nonneg _) hy).trans hx
    rw [energy_eq]
    linarith only [show w.1 ^ 2 ≤ 1 by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2,
      show (w.1 * w.2) ^ 2 ≤ 1 by simpa using pow_le_pow_left₀ (abs_nonneg _) h 2]
  dsimp only
  rw [← Real.log_le_log_iff (Real.exp_pos _) (D.relative_pos _ _),
    ← Real.log_le_log_iff (D.relative_pos _ _) (Real.exp_pos _), D.log_relative, Real.log_exp,
    Real.log_exp, experiment]
  constructor <;> linarith only [hl, hu, D.energy_ge w,
    mul_le_mul_of_nonneg_left hz curvature_pos.le]

end Rati.SLT.DiscountProbe.Intervention
