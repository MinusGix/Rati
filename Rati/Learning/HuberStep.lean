/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecialFunctions.Exp

/-! # A discrete occupation inequality

A smoothed absolute value has a quadratic gain on steps contained
in its central interval. Its linear growth controls the total gain.
The width may increase and the score may have an additive drift.
-/

noncomputable section
namespace Rati.Learning.Huber
open Set Filter Real
open scoped Topology

variable {x y z h r d v u c : ℝ}

def slope (h x : ℝ) := max (-1) (min 1 (x / h))

def affine (h x u : ℝ) := u * x + h * (1 - u ^ 2) / 2

def energy (h x : ℝ) := affine h x (slope h x)

theorem slope_le (h x : ℝ) : |slope h x| ≤ 1 :=
  abs_le.mpr ⟨le_max_left _ _, max_le (by norm_num) (min_le_left _ _)⟩

theorem slope_inner (hh : 0 < h) (hx : |x| ≤ h) : slope h x = x / h := by
  rw [slope, min_eq_right ((div_le_one hh).mpr (abs_le.mp hx).2)]
  apply max_eq_right
  rw [le_div_iff₀ hh, neg_one_mul]
  exact (abs_le.mp hx).1

theorem support (hh : 0 < h) (hu : |u| ≤ 1) (x : ℝ) : affine h x u ≤ energy h x := by
  rw [energy]
  rcases le_total |x| h with hx | hx
  · rw [slope_inner hh hx]
    unfold affine
    field_simp
    nlinarith only [sq_nonneg (x - h * u)]
  rcases le_total 0 x with ht | ht
  · rw [abs_of_nonneg ht] at hx
    have he : slope h x = 1 := by
      rw [slope, min_eq_left ((one_le_div hh).mpr hx), max_eq_right (by norm_num : (-1 : ℝ) ≤ 1)]
    rw [he]
    unfold affine
    nlinarith only [mul_nonneg (sub_nonneg.mpr (abs_le.mp hu).2) (sub_nonneg.mpr hx),
      mul_nonneg hh.le (sq_nonneg (1 - u))]
  rw [abs_of_nonpos ht] at hx
  have he : slope h x = -1 := by
    apply max_eq_left
    exact (min_le_right _ _).trans ((div_le_iff₀ hh).mpr (by linarith only [hx]))
  rw [he]
  unfold affine
  nlinarith only [mul_nonneg (sub_nonneg.mpr (abs_le.mp hu).1) (sub_nonneg.mpr hx),
    mul_nonneg hh.le (sq_nonneg (1 + u))]

theorem lower (hh : 0 < h) (x : ℝ) : |x| ≤ energy h x := by
  rw [abs_le]
  constructor
  · have he := support hh (by norm_num : |(-1 : ℝ)| ≤ 1) x
    unfold affine at he
    linarith only [he]
  simpa only [affine, one_mul, one_pow, sub_self, mul_zero, zero_div, add_zero] using
    support hh (by norm_num : |(1 : ℝ)| ≤ 1) x

theorem upper (hh : 0 ≤ h) (x : ℝ) : energy h x ≤ |x| + h / 2 := by
  rw [energy, affine]
  exact add_le_add ((le_abs_self _).trans ((abs_mul _ _).trans_le
    (mul_le_of_le_one_left (abs_nonneg x) (slope_le h x))))
    (div_le_div_of_nonneg_right (mul_le_of_le_one_right hh
      (sub_le_self _ (sq_nonneg _))) zero_le_two)

def gain (h x d : ℝ) := if |x| + |d| ≤ h then d ^ 2 else 0

theorem gain_nonneg (h x d : ℝ) : 0 ≤ gain h x d := by
  unfold gain
  split
  · exact sq_nonneg _
  exact le_rfl

theorem next (hh : 0 < h) (x d : ℝ) :
    energy h x + slope h x * d + gain h x d / (2 * h) ≤ energy h (x + d) := by
  rw [gain]
  split
  · next ha =>
    have hx := (le_add_of_nonneg_right (abs_nonneg d)).trans ha
    have hy := (abs_add_le x d).trans ha
    rw [energy, energy, slope_inner hh hx, slope_inner hh hy, affine, affine]
    exact le_of_eq (by field_simp; ring)
  rw [zero_div, add_zero, energy]
  refine le_trans ?_ (support hh (slope_le h x) _)
  unfold affine
  exact le_of_eq (by ring)

theorem move (hh : 0 < h) (hr : h ≤ r) (x v : ℝ) :
    energy h x ≤ energy r (x + v) + |v| := by
  have hu := (sq_le_one_iff_abs_le_one _).mpr (slope_le h x)
  have hv : -(slope h x * v) ≤ |v| :=
    (neg_le_abs _).trans ((abs_mul _ _).trans_le
      (mul_le_of_le_one_left (abs_nonneg _) (slope_le h x)))
  have he := support (hh.trans_le hr) (slope_le h x) (x + v)
  rw [energy]
  unfold affine at he ⊢
  linarith only [he, hv, mul_le_mul_of_nonneg_right hr (sub_nonneg.mpr hu)]

theorem step (hh : 0 < h) (hr : h ≤ r) (hc : r ≤ c) (x d v : ℝ) :
    gain h x d ≤ 2 * c * (energy r (x + d + v) - energy h x - slope h x * d + |v|) := by
  have hp := hh.trans_le (hr.trans hc)
  rw [← div_le_iff₀' (by positivity : 0 < 2 * c)]
  refine (div_le_div_of_nonneg_left (gain_nonneg _ _ _) (by positivity)
    (mul_le_mul_of_nonneg_left (hr.trans hc) zero_le_two)).trans ?_
  linarith only [next hh x d, move hh hr (x + d) v]

end Rati.Learning.Huber
