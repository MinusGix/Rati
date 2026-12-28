/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalVolumeUpper

/-!
# Exponential control of the two normalized losses
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open MeasureTheory Filter Set BinaryEvidence

def signalConstant (x : ℝ) := 16 / coefficient x

def speedConstant (x : ℝ) := max (4 / coefficient x) ((12 / coefficient x) ^ 3)

variable {x b : ℝ} {n : ℕ} {w : ℝ × ℝ}

theorem signalConstant_pos (hx : x ≠ 0) : 0 < signalConstant x :=
  div_pos (by norm_num) (coefficient_pos hx)

theorem speedConstant_pos (hx : x ≠ 0) : 0 < speedConstant x :=
  lt_max_of_lt_left (div_pos (by norm_num) (coefficient_pos hx))

namespace Valid

variable (h : Valid b n)
include h

theorem error_exp (hx : x ≠ 0) (w : ℝ × ℝ) :
    error x b n w ^ 2 ≤ 4 / coefficient x * noise b n ^ 2 * Real.exp (level x b n w / 4) := by
  have hc := coefficient_pos hx
  have hi := h.ip
  rw [h.noise_sq,level]
  field_simp
  linarith only [Real.add_one_le_exp (error x b n w ^ 2 * coefficient x * info b n / 4)]

theorem signal_exp (hx : |x| ≤ 1) (hx' : x ≠ 0) (hw : |w.1| ≤ 1) :
    (w.1 - x) ^ 2 ≤ signalConstant x * rewardWidth b n ^ 2 * Real.exp (level x b n w / 4) := by
  have he : |w.1 - x| ≤ 2 * load b n * error x b n w := by
    rcases (error_mem x b n w).2.eq_or_lt with hh|hh
    · rw [hh,mul_one]
      exact (abs_sub _ _).trans (by linarith only [hx,hw,h.four])
    exact (parameter_bounds h hx hx' hw hh).2.trans
      (mul_le_mul_of_nonneg_right (by linarith only [h.four]) (error_mem _ _ _ _).1)
  rw [← sq_abs]
  refine (pow_le_pow_left₀ (abs_nonneg _) he 2).trans ?_
  rw [mul_pow]
  refine (mul_le_mul_of_nonneg_left (h.error_exp hx' w) (sq_nonneg _)).trans_eq ?_
  unfold signalConstant rewardWidth
  ring

theorem far_exp (hx : x ≠ 0) :
    1 ≤ (12 / coefficient x) ^ 3 * speedWidth b n ^ 2 *
      Real.exp (coefficient x * info b n / 4) := by
  have hi := h.ip
  have hc := coefficient_pos hx
  have hw := h.wp
  have he : (coefficient x * info b n / 12) ^ 3 ≤ Real.exp (coefficient x * info b n / 4) := by
    refine (pow_le_pow_left₀ (by positivity)
      ((le_add_of_nonneg_right zero_le_one).trans (Real.add_one_le_exp _)) 3).trans_eq ?_
    rw [← Real.exp_nat_mul]
    congr 1
    push_cast
    ring
  refine le_trans ?_ (mul_le_mul_of_nonneg_left he (by positivity :
    0 ≤ (12 / coefficient x) ^ 3 * speedWidth b n ^ 2))
  rw [speedWidth,div_pow (noise b n),h.noise_sq]
  field_simp
  exact pow_le_pow_left₀ hw.le h.width_le_info _

theorem speed_exp (hx : |x| ≤ 1) (hx' : x ≠ 0) (hw : |w.1| ≤ 1) :
    min 1 ((w.2 - b) ^ 2) ≤ speedConstant x * speedWidth b n ^ 2 *
      Real.exp (level x b n w / 4) := by
  rcases (error_mem x b n w).2.eq_or_lt with he|he
  · rw [level,he,one_pow,mul_one]
    exact (min_le_left _ _).trans ((h.far_exp hx').trans
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
        (Real.exp_pos _).le))
  have ht := pow_le_pow_left₀ (mul_nonneg (abs_nonneg _) h.wp.le)
    (parameter_bounds h hx hx' hw he).1 2
  rw [mul_pow,sq_abs,sub_sq_comm] at ht
  refine (min_le_right _ _).trans ?_
  rw [speedWidth,div_pow,← mul_div_assoc,div_mul_eq_mul_div,le_div_iff₀ (sq_pos_of_pos h.wp)]
  exact ht.trans ((h.error_exp hx' w).trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _)) (Real.exp_pos _).le))

end Valid

end Rati.SLT.DiscountProbe.Ages.SpeedBand
