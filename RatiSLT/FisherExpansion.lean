/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeCalculus
import RatiSLT.ProbeInformation

/-! # A quadratic expansion at a moving signal

The two arguments of the divergence can both move. Freeze the
curvature at a third signal, which will be the data-generating
value. Symmetrizing the estimate also controls the likelihood
score at a single Newton step from that value.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Fisher
open MeasureTheory Set Filter Real
open scoped Topology ENNReal

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {u v w x y z r b c : ℝ}

/-- The local center used for the normal approximation. -/
def center (d : ι → ℝ) (a : ι → Bool) (u : ℝ) :=
  u + score d u a / information d u

theorem sech_error (x y : ℝ) :
    |(1 - tanh y ^ 2) - (1 - tanh x ^ 2)| ≤ 2 * |y - x| := by
  have hh : |tanh y + tanh x| ≤ 2 :=
    (abs_add_le _ _).trans (by linarith only [tanh_abs_le_one y, tanh_abs_le_one x])
  rw [sub_sub_sub_cancel_left, abs_sub_comm, sq_sub_sq, abs_mul]
  exact mul_le_mul hh (tanh_lipschitz _ _) (abs_nonneg _) zero_le_two

theorem between (hd : |x| ≤ 1) (hz : z ∈ uIcc (x * v) (x * w)) (u : ℝ) :
    |z - x * u| ≤ |v - u| + |w - u| := by
  have hh (t : ℝ) : |x * t - x * u| ≤ |t - u| := by
    rw [← mul_sub, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) hd
  have he (t : ℝ) (ht : |t - u| ≤ |v - u| + |w - u|) :
      x * t ∈ Icc (x * u - (|v - u| + |w - u|)) (x * u + (|v - u| + |w - u|)) := by
    obtain ⟨hl, hr⟩ := abs_le.mp ((hh t).trans ht)
    exact ⟨by linarith only [hl], by linarith only [hr]⟩
  obtain ⟨hl, hr⟩ := uIcc_subset_Icc (he v (le_add_of_nonneg_right (abs_nonneg _)))
    (he w (le_add_of_nonneg_left (abs_nonneg _))) hz
  exact abs_le.mpr ⟨by linarith only [hl], by linarith only [hr]⟩

theorem divergence_error (hd : ∀ i, |d i| ≤ 1) (u v w : ℝ) :
    |divergence d v w - information d u * (w - v) ^ 2 / 2| ≤
      (|v - u| + |w - u|) * strength d * (w - v) ^ 2 := by
  unfold divergence information strength
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_sub_distrib, Finset.mul_sum, Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  obtain ⟨z, hz, he⟩ := kl_choice_taylor (d i * v) (d i * w)
  have hh := (sech_error (d i * u) z).trans
    (mul_le_mul_of_nonneg_left (between (hd i) hz u) zero_le_two)
  rw [he, ← mul_sub, mul_pow, ← tanh_sech]
  set q := (1 - tanh z ^ 2) - (1 - tanh (d i * u) ^ 2)
  have he' : (1 - tanh z ^ 2) * (d i ^ 2 * (w - v) ^ 2) / 2 -
      d i ^ 2 * (1 - tanh (d i * u) ^ 2) * (w - v) ^ 2 / 2 =
      q * d i ^ 2 * (w - v) ^ 2 / 2 := by unfold q; ring
  rw [he', abs_div, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (d i)),
    abs_of_nonneg (sq_nonneg (w - v)), abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  have hi := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hh (sq_nonneg (d i))) (sq_nonneg (w - v))
  linarith only [hi]

theorem score_error (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (u v : ℝ) :
    |score d u a - score d v a - information d u * (v - u)| ≤
      2 * strength d * (v - u) ^ 2 := by
  by_cases he : v = u
  · simp [he]
  have hp := abs_pos.mpr (sub_ne_zero.mpr he)
  have h₁ := divergence_error hd u u v
  have h₂ := divergence_error hd u v u
  rw [sub_self, abs_zero, zero_add] at h₁
  rw [sub_self, abs_zero, add_zero, sub_sq_comm u v] at h₂
  apply (mul_le_mul_iff_left₀ hp).mp
  rw [← abs_mul, sub_mul, score_difference, mul_assoc, ← sq]
  have hj := (abs_add_le _ _).trans (add_le_add h₁ h₂)
  convert hj using 1
  · congr 1
    ring
  ring

theorem center_score (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1)
    (hi : 0 < information d u) (a : ι → Bool) :
    |score d (center d a u) a| ≤ score d u a ^ 2 / information d u / curvature := by
  have hh := score_error hd a u (center d a u)
  rw [center, add_sub_cancel_left, mul_div_cancel₀ _ hi.ne',
    sub_right_comm, sub_self, zero_sub, abs_neg] at hh
  refine hh.trans ?_
  have hl := mul_le_mul_of_nonneg_right (information_lower hd hu)
    (sq_nonneg (score d u a / information d u))
  rw [le_div_iff₀ curvature_pos]
  have ht : information d u * (score d u a / information d u) ^ 2 =
      score d u a ^ 2 / information d u := by
    rw [div_pow, sq (information d u), ← div_div, mul_div_cancel₀ _ hi.ne']
  rw [ht] at hl
  linarith only [hl]

end Rati.SLT.DiscountProbe.Fisher
