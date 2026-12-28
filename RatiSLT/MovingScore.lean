/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreMoments
import RatiSLT.MovingWindow

/-! # Reading the moving loss scale from the score

Use b = log U and j = t / b. For a data-generating signal inside
the cutoff, the squared standardized score divided by 2b estimates
j x²/2. The rescaled direct posterior risk estimates the same loss.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Filter
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {x j b B : ℝ}

def scoreRadius (j b B : ℝ) := √(B / b) + 8 / j

def scoreGap (j b B : ℝ) :=
  scoreRadius j b B * (scoreRadius j b B + 4) / 2

def riskGap (j b : ℝ) := 1 / (2 * b) + 25 * errorCoeff / (2 * j)

private theorem signal_small (hj : 0 < j) (hx : x ^ 2 / 2 ≤ 1 / j) :
    √j * |x| ≤ 2 := by
  rw [← sq_le_sq₀ (by positivity) zero_le_two, mul_pow, Real.sq_sqrt hj.le, sq_abs]
  linarith only [(le_div_iff₀ hj).mp hx]

theorem signal_score (hd : ∀ i, |d i| ≤ 1) (hj : 0 < j) (hb : 1 ≤ b)
    (ht : time d = j * b) (hx : x ^ 2 / 2 ≤ 1 / j)
    (ha : score d x a ^ 2 ≤ B * time d) :
    |√j * (score d 0 a / time d) - √j * x| ≤ scoreRadius j b B := by
  have hp := time_pos d
  have hq := zero_lt_one.trans_le hb
  have hz : √j * |score d x a| / time d ≤ √(B / b) := by
    rw [Real.le_sqrt (by positivity) (by
      have hB := nonneg_of_mul_nonneg_left ((sq_nonneg _).trans ha) hp
      exact div_nonneg hB hq.le), div_pow, mul_pow, Real.sq_sqrt hj.le, sq_abs]
    rw [div_le_div_iff₀ (by positivity) hq]
    calc
      _ ≤ j * (B * time d) * b :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left ha hj.le) hq.le
      _ = _ := by rw [ht]; ring
  have hr : (2 + time d * x ^ 2) / time d ≤ 4 / j := by
    rw [add_div, mul_div_cancel_left₀ _ hp.ne', show (4 : ℝ) = 2 + 2 by norm_num, add_div]
    exact add_le_add (div_le_div_of_nonneg_left zero_le_two hj
      (ht.symm ▸ le_mul_of_one_le_right hj.le hb)) (by
        rw [le_div_iff₀ hj]; linarith only [(le_div_iff₀ hj).mp hx])
  have hr' := mul_le_mul (signal_small hj hx) hr (by positivity) zero_le_two
  have hh := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (score_remainder hd a x) (Real.sqrt_nonneg j)) hp.le
  rw [show √j * (score d 0 a / time d) - √j * x =
      √j * score d x a / time d -
      √j * (score d x a - score d 0 a + time d * x) / time d by field_simp; ring]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rwa [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hp]
  rw [abs_div, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _), abs_of_pos hp]
  refine hh.trans ?_
  exact le_trans (le_of_eq (by ring : _ = √j * |x| * ((2 + time d * x ^ 2) / time d)))
    (hr'.trans_eq (by ring))

theorem squared_score (hd : ∀ i, |d i| ≤ 1) (hj : 0 < j) (hb : 1 ≤ b)
    (ht : time d = j * b) (hx : x ^ 2 / 2 ≤ 1 / j)
    (ha : score d x a ^ 2 ≤ B * time d) :
    |tilt d a ^ 2 / (2 * b) - j * (x ^ 2 / 2)| ≤ scoreGap j b B := by
  have hp := time_pos d
  have hq := zero_lt_one.trans_le hb
  let y := √j * (score d 0 a / time d)
  let z := √j * x
  have h : |y - z| ≤ scoreRadius j b B := signal_score hd hj hb ht hx ha
  have hz : |z| ≤ 2 := by
    rw [show z = √j * x from rfl, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
    exact signal_small hj hx
  have hu : |y + z| ≤ scoreRadius j b B + 4 := by
    have hl := abs_add_le (y - z) (z + z)
    rw [sub_add_add_cancel] at hl
    linarith only [hl, abs_add_le z z, h, hz]
  have he : tilt d a ^ 2 / (2 * b) - j * (x ^ 2 / 2) = (y - z) * (y + z) / 2 := by
    rw [show (y - z) * (y + z) = y ^ 2 - z ^ 2 by ring, tilt, div_pow, root_sq]
    simp only [y, z, mul_pow, Real.sq_sqrt hj.le, ht]
    field_simp
  rw [he, abs_div, abs_mul, abs_of_pos (zero_lt_two : (0 : ℝ) < 2)]
  exact div_le_div_of_nonneg_right (mul_le_mul h hu (abs_nonneg _)
    ((abs_nonneg _).trans h)) zero_le_two

theorem scaled_cost_score (hd : ∀ i, |d i| ≤ 1) (hj : 0 < j) (hb : 1 ≤ b)
    (ht : time d = j * b) (hs : tilt d a ^ 2 / (2 * b) ≤ 2) :
    |j * directCost (likelihood d a) / 2 - tilt d a ^ 2 / (2 * b)| ≤ riskGap j b := by
  have hp := time_pos d
  have hq := zero_lt_one.trans_le hb
  have hk := errorCoeff_pos
  have hu : 1 + tilt d a ^ 2 ≤ 5 * b := by
    linarith only [hb, (div_le_iff₀ (by positivity : 0 < 2 * b)).mp hs]
  have hu' := (square_error hd a).trans ((polynomial_le _).trans
    (mul_le_mul_of_nonneg_left (sq_le_sq₀ (by positivity) (by positivity) |>.mpr hu) hk.le))
  let D := directCost (likelihood d a)
  let z := tilt d a
  have hh : |time d * D - (1 + z ^ 2)| ≤ errorCoeff * (5 * b) ^ 2 / time d :=
    (le_div_iff₀' hp).mpr hu'
  have he : j * D / 2 - z ^ 2 / (2 * b) =
      (1 + (time d * D - (1 + z ^ 2))) / (2 * b) := by rw [ht]; field_simp; ring
  change |j * D / 2 - z ^ 2 / (2 * b)| ≤ _
  rw [he, abs_div, abs_of_pos (show 0 < 2 * b by positivity)]
  refine (div_le_div_of_nonneg_right ((abs_add_le _ _).trans
    (add_le_add le_rfl hh)) (by positivity)).trans_eq ?_
  rw [abs_one, ht, riskGap]
  field_simp
  ring

theorem scaled_cost (hd : ∀ i, |d i| ≤ 1) (hj : 0 < j) (hb : 1 ≤ b)
    (ht : time d = j * b) (hx : x ^ 2 / 2 ≤ 1 / j)
    (ha : score d x a ^ 2 ≤ B * time d)
    (he : scoreGap j b B ≤ 1) :
    |j * directCost (likelihood d a) / 2 - j * (x ^ 2 / 2)| ≤
      riskGap j b + scoreGap j b B := by
  have hs := squared_score hd hj hb ht hx ha
  have hu : tilt d a ^ 2 / (2 * b) ≤ 2 := by
    linarith only [(abs_le.mp hs).2, he, (le_div_iff₀' hj).mp hx]
  exact (abs_sub_le _ _ _).trans (add_le_add (scaled_cost_score hd hj hb ht hu) hs)

variable {l m : ℝ} {T R U J : ℕ → ℝ}

theorem scoreGap_zero (h : Spike.Window l m T R U J) (B : ℝ) :
    Tendsto (fun n => scoreGap (J n) (Real.log (U n)) B) atTop (𝓝 0) := by
  have hv := Real.tendsto_log_atTop.comp h.grows
  have hr := ((tendsto_const_nhds (x := B)).div_atTop hv).sqrt.add
    ((tendsto_const_nhds (x := (8 : ℝ))).div_atTop h.narrows)
  rw [Real.sqrt_zero, add_zero] at hr
  simpa only [zero_mul, zero_div, scoreGap, scoreRadius, Function.comp_apply] using
    (hr.mul (hr.add_const 4)).div_const 2

theorem riskGap_zero (h : Spike.Window l m T R U J) :
    Tendsto (fun n => riskGap (J n) (Real.log (U n))) atTop (𝓝 0) := by
  have hv := Real.tendsto_log_atTop.comp h.grows
  have hr := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop (hv.const_mul_atTop zero_lt_two)
  have hs := (tendsto_const_nhds (x := 25 * errorCoeff)).div_atTop
    (h.narrows.const_mul_atTop zero_lt_two)
  simpa only [zero_add, riskGap, Function.comp_apply] using hr.add hs

end Rati.SLT.DiscountProbe.Local
