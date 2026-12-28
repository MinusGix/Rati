/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorMoments

/-! # A polynomial remainder for the posterior score identity -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {a : ι → Bool}
  {g h : ℝ → ℝ} {x : ℝ}

theorem tanh_cubic (x : ℝ) : |Real.tanh x - x| ≤ x ^ 2 * |x| := by
  have h := (convex_Icc (-|x|) |x|).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := fun z : ℝ => Real.tanh z - z) (f' := fun z => (Real.cosh z ^ 2)⁻¹ - 1) (C := x ^ 2)
    (fun z _ => ((deriv_tanh z).sub (hasDerivAt_id' z)).hasDerivWithinAt)
    (fun z hz => by
      rw [Real.norm_eq_abs, ← tanh_sech, sub_right_comm, sub_self, zero_sub, abs_neg,
        abs_of_nonneg (sq_nonneg _)]
      exact sq_le_sq.mpr ((tanh_abs_le z).trans (abs_le.mpr hz)))
    (abs_le.mp (show |(0 : ℝ)| ≤ |x| by simp)) (abs_le.mp (le_refl |x|))
  simpa only [Real.tanh_zero, sub_zero, Real.norm_eq_abs] using h

theorem score_remainder (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (x : ℝ) :
    |score d x a - score d 0 a + time d * x| ≤ (2 + time d * x ^ 2) * |x| := by
  have he : |score d x a - score d 0 a + strength d * x| ≤ strength d * x ^ 2 * |x| := by
    unfold score strength
    rw [← Finset.sum_sub_distrib, Finset.sum_mul, ← Finset.sum_add_distrib, Finset.sum_mul,
      Finset.sum_mul]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
    have hs : scoreTerm (d i) x (a i) - scoreTerm (d i) 0 (a i) + d i ^ 2 * x =
        -(d i * (Real.tanh (d i * x) - d i * x)) := by
      simp only [scoreTerm, mul_zero, Real.tanh_zero]
      ring
    rw [hs, abs_neg, abs_mul]
    refine (mul_le_of_le_one_left (abs_nonneg _) (hd i)).trans ((tanh_cubic _).trans ?_)
    rw [mul_pow, abs_mul]
    exact mul_le_mul_of_nonneg_left (mul_le_of_le_one_left (abs_nonneg _) (hd i)) (by positivity)
  rw [show score d x a - score d 0 a + time d * x =
    score d x a - score d 0 a + strength d * x + 2 * x by unfold time; ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  unfold time
  linarith only [he, mul_nonneg (sq_nonneg x) (abs_nonneg x)]

private theorem error_poly {q z b e : ℝ} (hq : 0 ≤ q) (hz : 0 ≤ z)
    (hb : |b| ≤ (q + z) / 2) (he : |e| ≤ (q + |b|) * (2 + q)) :
    |-3 * q - 2 * b - q * (z - q) + e| ≤ 10 * ((1 + z) ^ 2 + q ^ 2) := by
  have hh := he.trans (mul_le_mul_of_nonneg_right
    (add_le_add le_rfl hb) (show 0 ≤ 2 + q by positivity))
  rw [abs_le]
  constructor <;> linarith only [(abs_le.mp hh).1, (abs_le.mp hh).2, (abs_le.mp hb).1,
    (abs_le.mp hb).2, hq, hz, sq_nonneg (q - z), sq_nonneg (q - 1), sq_nonneg z, sq_nonneg q,
    mul_nonneg hq hz]

def test (d : ι → ℝ) (a : ι → Bool) (x : ℝ) :=
  (x + score d 0 a / time d) * (1 - x ^ 2)

def testDeriv (d : ι → ℝ) (a : ι → Bool) (x : ℝ) :=
  1 - 3 * x ^ 2 - 2 * (score d 0 a / time d) * x

def residual (d : ι → ℝ) (a : ι → Bool) (x : ℝ) :=
  testDeriv d a x + test d a x * score d x a -
    (1 + tilt d a ^ 2 - time d * x ^ 2)

private theorem residual_eq (d : ι → ℝ) (a : ι → Bool) (x : ℝ) :
    time d * residual d a x =
      -3 * (time d * x ^ 2) - 2 * (score d 0 a * x) -
        time d * x ^ 2 * (tilt d a ^ 2 - time d * x ^ 2) +
      (time d * x + score d 0 a) * (1 - x ^ 2) * (score d x a - score d 0 a + time d * x) := by
  have ht := time_pos d
  rw [residual, testDeriv, test, tilt_sq]
  field_simp
  ring

theorem residual_bound (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (hx : |x| ≤ 1) :
    time d * |residual d a x| ≤ 10 * ((1 + tilt d a ^ 2) ^ 2 + (time d * x ^ 2) ^ 2) := by
  have ht := time_pos d
  have hs : score d 0 a ^ 2 ≤ tilt d a ^ 2 * time d := by
    rw [tilt_sq, div_mul_cancel₀ _ ht.ne']
  have hh := score_product_bounds (z := x) zero_lt_one ht hs
  have hb : |score d 0 a * x| ≤ (time d * x ^ 2 + tilt d a ^ 2) / 2 := by
    rw [abs_le]
    constructor <;> linarith only [hh.1, hh.2]
  rw [show time d * |residual d a x| = |time d * residual d a x| by
    rw [abs_mul, abs_of_pos ht], residual_eq]
  refine error_poly (by positivity) (sq_nonneg _) hb ?_
  rw [abs_mul, abs_mul]
  have hl : |1 - x ^ 2| ≤ 1 := by
    have hu : x ^ 2 ≤ 1 := by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2
    rw [abs_of_nonneg (sub_nonneg.mpr hu)]
    exact sub_le_self _ (sq_nonneg _)
  have he := (mul_le_of_le_one_right (abs_nonneg (time d * x + score d 0 a)) hl).trans
    (abs_add_le _ _)
  refine (mul_le_mul he (score_remainder hd a x) (abs_nonneg _) (by positivity)).trans_eq ?_
  rw [abs_mul, abs_of_pos ht, abs_mul, mul_comm (2 + time d * x ^ 2) |x|,
    ← mul_assoc, add_mul,
    mul_assoc, ← sq, sq_abs]

end Rati.SLT.DiscountProbe.Local
