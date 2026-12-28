/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CornerVolume

/-!
# Posterior loss envelopes at a constrained signal

Nearby alternatives cannot trade a larger signal for faster decay.
The clipped speed loss is also controlled away from the local region.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Set

def cornerSignalConstant (x : ℝ) := 64 / coefficient x

def cornerSpeedConstant (x : ℝ) := max (16 / coefficient x) (16 * (48 / coefficient x) ^ 3)

variable {x b : ℝ} {w : ℝ × ℝ} {n : ℕ}

theorem cornerSignalConstant_pos (hx : x ≠ 0) : 0 < cornerSignalConstant x :=
  div_pos (by norm_num) (coefficient_pos hx)

theorem cornerSpeedConstant_pos (hx : x ≠ 0) : 0 < cornerSpeedConstant x :=
  lt_max_of_lt_left (div_pos (by norm_num) (coefficient_pos hx))

namespace Valid

variable (h : Valid b n)
include h

theorem corner_signal (hx : |x| ≤ 1) (hx' : x ≠ 0)
    (hw : |w.1| ≤ 1) (ha : constrained x b w.2) :
    (w.1 - x)^2 ≤ cornerSignalConstant x * noise b n ^ 2 * Real.exp (level x b n w / 4) := by
  have he : |w.1 - x| ≤ 4 * error x b n w := by
    rcases lt_or_ge (error x b n w) (1/2) with hl|hl
    · linarith only [(h.constrained_bound hx hx' hw ha hl).1,(error_mem x b n w).1]
    exact (abs_sub _ _).trans (by linarith only [hw,hx,hl])
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (h.error_exp hx' w) (sq_nonneg _)).trans_eq ?_
  unfold cornerSignalConstant
  ring

theorem corner_far (hx : x ≠ 0) (he : 1 / 2 ≤ error x b n w) :
    1 ≤ 16 * (48 / coefficient x) ^ 3 * cornerWidth b n ^ 2 *
      Real.exp (level x b n w / 4) := by
  have hi := h.ip
  have hc := coefficient_pos hx
  have hl : coefficient x * info b n / 16 ≤ level x b n w / 4 := by
    unfold level
    linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) he 2)
      (mul_pos hc hi).le]
  have hu : (coefficient x * info b n / 48) ^ 3 ≤ Real.exp (level x b n w / 4) := by
    refine (pow_le_pow_left₀ (by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) 3).trans ?_
    rw [← Real.exp_nat_mul, Real.exp_le_exp]
    push_cast
    linarith only [hl]
  have ht := pow_le_pow_left₀ (pow_nonneg h.noise_pos.le 3) h.corner_cube 2
  rw [← pow_mul,mul_comm (3 : ℕ),pow_mul,h.noise_sq,mul_pow,show (4:ℝ)^2 = 16 by norm_num] at ht
  have h₀ : 1 ≤ ((48 / coefficient x)^3 * (16 * cornerWidth b n ^ 2)) *
      (coefficient x * info b n / 48) ^ 3 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left ht (by positivity :
        0 ≤ (48 / coefficient x)^3)) (by positivity))
    field_simp
  rw [show 16 * (48 / coefficient x)^3 * cornerWidth b n ^ 2 =
    (48 / coefficient x)^3 * (16 * cornerWidth b n ^ 2) by ring]
  exact h₀.trans (mul_le_mul_of_nonneg_left hu (by positivity))

theorem corner_speed (hx : |x| ≤ 1) (hx' : x ≠ 0)
    (hw : |w.1| ≤ 1) (ha : constrained x b w.2) :
    min 1 ((w.2 - b)^2) ≤ cornerSpeedConstant x * cornerWidth b n ^ 2 *
      Real.exp (level x b n w / 4) := by
  rcases lt_or_ge (error x b n w) (1/2) with he|he
  · have ht := pow_le_pow_left₀ (mul_nonneg h.lp.le (abs_nonneg _))
      (h.constrained_bound hx hx' hw ha he).2 2
    rw [mul_pow,mul_pow,sq_abs] at ht
    refine (min_le_right _ _).trans ?_
    rw [cornerWidth,div_pow,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos h.lp),
      mul_comm ((w.2-b)^2)]
    refine ht.trans ((mul_le_mul_of_nonneg_left (h.error_exp hx' w) (sq_nonneg _)).trans ?_)
    rw [← mul_assoc,← mul_assoc,show (2:ℝ)^2 * (4 / coefficient x) = 16 / coefficient x by ring]
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_left _ _) (sq_nonneg _)) (Real.exp_pos _).le
  exact (min_le_left _ _).trans ((h.corner_far hx' he).trans
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
      (le_max_right _ _) (sq_nonneg _)) (Real.exp_pos _).le))

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
