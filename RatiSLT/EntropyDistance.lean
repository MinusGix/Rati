/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InformationRadius

/-! # Square-root divergence measures distance along a segment

Quadratic growth between any two mixture weights controls
differences of square roots, even near a moving reference.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L : ℝ} {x y : unitInterval}

theorem Geometry.sqrt_distance (h : Geometry P B k L)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hxy : x.val < y.val) (hy : y.val ≤ 1 / 2) :
    let d := √(divergence P y) - √(divergence P x)
    let e := B * (y.val - x.val) ^ 2
    k ^ 2 / (4 * L) * e ≤ d ^ 2 ∧ d ^ 2 ≤ 4 * L ^ 2 / k * e := by
  let X := divergence P x
  let Y := divergence P y
  let d := √Y - √X
  have hd := h.growth _ _ hxy.le hy
  have hx := h.bounds (hxy.le.trans hy)
  have hv := h.bounds hy
  have hp := x.property.1.trans_lt hxy
  have hX : 0 ≤ X := (mul_nonneg (mul_pos hk hb).le (sq_nonneg _)).trans hx.1
  have hY : 0 < Y := (mul_pos (mul_pos hk hb) (by positivity)).trans_le hv.1
  have he : √X ≤ √Y := sqrt_le_sqrt (h.strict hb hk hxy hy).le
  have hn : 0 ≤ d := sub_nonneg.mpr he
  have h₀ : d * (√Y + √X) = Y - X := by
    unfold d
    rw [mul_comm, ← sq_sub_sq, sq_sqrt hY.le, sq_sqrt hX]
  have h₁ : k * B * y.val * (y.val - x.val) ≤ d * (2 * √Y) := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (by linarith only [he] :
      √Y + √X ≤ 2 * √Y) hn)
    rw [h₀]
    refine le_trans ?_ hd.1
    linarith only [mul_nonneg (mul_nonneg (mul_pos hk hb).le x.property.1)
      (sub_nonneg.mpr hxy.le)]
  have h₂ : d * √Y ≤ 2 * L * B * y.val * (y.val - x.val) := by
    refine (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (sqrt_nonneg X)) hn).trans ?_
    rw [h₀]
    refine hd.2.trans ?_
    linarith only [mul_nonneg (mul_pos hl hb).le (sq_nonneg (y.val - x.val))]
  have hh : 0 < B * y.val ^ 2 := by positivity
  change k ^ 2 / (4 * L) * _ ≤ d ^ 2 ∧ d ^ 2 ≤ 4 * L ^ 2 / k * _
  constructor
  · have ht := pow_le_pow_left₀ (mul_nonneg (by positivity) (sub_nonneg.mpr hxy.le)) h₁ 2
    rw [mul_pow d, mul_pow (2 : ℝ), sq_sqrt hY.le] at ht
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    apply (mul_le_mul_iff_right₀ hh).mp
    linarith only [ht, mul_le_mul_of_nonneg_left hv.2 (sq_nonneg d)]
  have ht := pow_le_pow_left₀ (mul_nonneg hn (sqrt_nonneg _)) h₂ 2
  rw [mul_pow d, sq_sqrt hY.le] at ht
  rw [div_mul_eq_mul_div, le_div_iff₀ hk]
  apply (mul_le_mul_iff_right₀ hh).mp
  linarith only [ht, mul_le_mul_of_nonneg_left hv.1 (sq_nonneg d)]

end Rati.SLT.Switch
