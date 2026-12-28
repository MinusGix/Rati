/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorError

/-! # Moment estimates for the standardized score -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {g h : ℝ → ℝ} {x z : ℝ}

theorem momentBound_le (m : ℕ) (z : ℝ) :
    momentBound m z ≤ momentBound m 1 * (1 + z ^ 2) := by
  unfold momentBound penalty
  rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right (half_pos curvature_pos)]
  have hk := curvature_pos
  have hm : 0 ≤ ((2 * m + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  rw [div_eq_mul_inv, div_eq_mul_inv]
  linarith only [mul_nonneg hm (sq_nonneg z), mul_nonneg hk.le (sq_nonneg z),
    (by positivity : 0 ≤ (2 * curvature)⁻¹)]

def errorCoeff := 10 * (1 + momentBound 2 1 ^ 2)

theorem polynomial_le (z : ℝ) : polynomial z ≤ errorCoeff * (1 + z ^ 2) ^ 2 := by
  have h := pow_le_pow_left₀ (momentBound_pos 2 z).le (momentBound_le 2 z) 2
  rw [mul_pow] at h
  unfold polynomial errorCoeff
  linarith only [h]

theorem errorCoeff_pos : 0 < errorCoeff := by unfold errorCoeff; positivity

theorem polynomial_exp (z : ℝ) :
    polynomial z ≤ 64 * errorCoeff * Real.exp (z ^ 2 / 4) := by
  have hx : 1 + z ^ 2 ≤ 8 * Real.exp (z ^ 2 / 8) := by
    linarith only [Real.add_one_le_exp (z ^ 2 / 8)]
  have h := pow_le_pow_left₀ (by positivity) hx 2
  rw [mul_pow, sq (Real.exp _), ← Real.exp_add, show z ^ 2 / 8 + z ^ 2 / 8 = z ^ 2 / 4 by ring] at h
  exact (polynomial_le z).trans ((mul_le_mul_of_nonneg_left h errorCoeff_pos.le).trans_eq
    (by ring))

variable [DecidableEq ι]

theorem tilt_moment (d : ι → ℝ) :
    (probeChannel d 0).expect (fun a => tilt d a ^ 2) = strength d / time d := by
  simp only [tilt_sq, div_eq_mul_inv, ProbDist.expect_mul_const, score_square_mean,
    information_zero]

theorem tilt_exp (d : ι → ℝ) :
    (probeChannel d 0).expect (fun a => Real.exp (tilt d a ^ 2 / 4)) ≤ Real.sqrt 2 := by
  simp_rw [tilt_sq, div_div, mul_comm (time d)]
  exact score_exp_square d 0

theorem mean_polynomial (d : ι → ℝ) :
    (probeChannel d 0).expect (fun a => polynomial (tilt d a)) ≤
      64 * errorCoeff * Real.sqrt 2 := by
  refine ((probeChannel d 0).expect_mono fun a => polynomial_exp (tilt d a)).trans ?_
  rw [ProbDist.expect_const_mul]
  exact mul_le_mul_of_nonneg_left (tilt_exp d) (by have := errorCoeff_pos; positivity)

theorem score_powers (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (probeChannel d 0).expect (fun a => (1 + tilt d a ^ 2) ^ m) ≤ C := by
  obtain ⟨B, hb, he⟩ := rpow_le_exp (Nat.cast_nonneg (α := ℝ) m)
    (by norm_num : (0 : ℝ) < 1 / 4)
  refine ⟨B * Real.exp (1 / 4) * Real.sqrt 2, by positivity, fun {_} _ _ d => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (tilt_exp d)
    (show 0 ≤ B * Real.exp (1 / 4) by positivity))
  rw [← ProbDist.expect_const_mul]
  refine (probeChannel d 0).expect_mono fun a => ?_
  rw [mul_assoc, ← Real.exp_add, ← Real.rpow_natCast]
  convert he (1 + tilt d a ^ 2) (by positivity) using 3
  ring

theorem direct_powers (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) →
      (probeChannel d 0).expect (fun a => (time d * directCost (likelihood d a)) ^ m) ≤ C := by
  obtain ⟨C, hc, he⟩ := score_powers m
  have hp := momentBound_pos 1 1
  refine ⟨momentBound 1 1 ^ m * C, by positivity, fun {_} _ _ d hd => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he d)
    (show 0 ≤ momentBound 1 1 ^ m by positivity))
  rw [← ProbDist.expect_const_mul]
  refine (probeChannel d 0).expect_mono fun a => ?_
  rw [← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (time_pos d).le (directCost_nonneg
    (fun x => (likelihood_pos d a x).le))) ((scaled_square_le hd a).trans (momentBound_le _ _)) m

theorem error_powers (m : ℕ) :
    ∃ C > (0 : ℝ), ∀ {I : Type*} [Fintype I] [DecidableEq I] (d : I → ℝ),
      (∀ i, |d i| ≤ 1) →
      (probeChannel d 0).expect (fun a => (time d *
        |time d * directCost (likelihood d a) - (1 + tilt d a ^ 2)|) ^ m) ≤ C := by
  obtain ⟨C, hc, he⟩ := score_powers (2 * m)
  have hp := errorCoeff_pos
  refine ⟨errorCoeff ^ m * C, by positivity, fun {_} _ _ d hd => ?_⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (he d)
    (show 0 ≤ errorCoeff ^ m by positivity))
  rw [← ProbDist.expect_const_mul]
  refine (probeChannel d 0).expect_mono fun a => ?_
  rw [pow_mul, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (time_pos d).le (abs_nonneg _))
    ((square_error hd a).trans (polynomial_le _)) m

end Rati.SLT.DiscountProbe.Local
