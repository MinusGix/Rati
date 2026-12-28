/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InversePrice

/-! # Strict decisions inside a narrow band of scores

The two reports d and r approximate 1 + z² and the Gaussian log
moment. The comparison uses c units per unit of standardized score,
with price gap larger than a constant number of these units.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Real Set Filter NormalBand
open scoped Topology
variable {a b c d r x z : ℝ}

theorem logShift_square (x z : ℝ) :
    logShift x - logShift z ≤ max 0 (x ^ 2 - z ^ 2) := by
  rcases le_total |x| |z| with h | h
  · have hu : logShift x ≤ logShift z := le_of_not_gt fun hh => h.not_gt (logShift_report.lt.mp hh)
    exact (sub_nonpos.mpr hu).trans (le_max_left _ _)
  have he := (logShift_gap (abs_nonneg _) h).2
  rw [logShift_report.abs, logShift_report.abs, sq_abs, sq_abs] at he
  exact he.trans (le_max_right _ _)

theorem inverse_high (hc : 0 < c) (he : |c * (d - (1 + z ^ 2))| < 1)
    (hr : |c * (r - logShift z)| < 1) (hb : 2 ≤ c * (logShift a - b))
    (hd : 1 + a ^ 2 ≤ d) : b < r := by
  have hh := mul_le_mul_of_nonneg_left (logShift_square a z) hc.le
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero] at hh
  have hl := mul_le_mul_of_nonneg_left hd hc.le
  apply (mul_lt_mul_iff_right₀ hc).mp
  rcases le_total 0 (c * (a ^ 2 - z ^ 2)) with h | h
  · rw [max_eq_right h] at hh
    linarith only [hh, hl, (abs_lt.mp he).2, (abs_lt.mp hr).1, hb]
  rw [max_eq_left h] at hh
  linarith only [hh, (abs_lt.mp hr).1, hb]

theorem inverse_low (hc : 0 < c) (he : |c * (d - (1 + z ^ 2))| < 1)
    (hr : |c * (r - logShift z)| < 1) (hb : 2 ≤ c * (b - logShift a))
    (hd : d ≤ 1 + a ^ 2) : r < b := by
  have hh := mul_le_mul_of_nonneg_left (logShift_square z a) hc.le
  rw [mul_max_of_nonneg _ _ hc.le, mul_zero] at hh
  have hl := mul_le_mul_of_nonneg_left hd hc.le
  apply (mul_lt_mul_iff_right₀ hc).mp
  rcases le_total 0 (c * (z ^ 2 - a ^ 2)) with h | h
  · rw [max_eq_right h] at hh
    linarith only [hh, hl, (abs_lt.mp he).1, (abs_lt.mp hr).2, hb]
  rw [max_eq_left h] at hh
  linarith only [hh, (abs_lt.mp hr).2, hb]

private theorem gap (ha : 0 < a) (hx : a ≤ x) (hx' : x ≤ 2 * a + 1)
    (hu : c * z ∈ Icc (1 : ℝ) 5) :
    a ≤ c * (z * x) ∧ c * (z * x) ≤ 10 * a + 5 := by
  rw [← mul_assoc]
  exact ⟨hx.trans (le_mul_of_one_le_left (ha.le.trans hx) hu.1),
    (mul_le_mul hu.2 hx' (ha.le.trans hx) (by norm_num)).trans_eq (by ring)⟩

theorem split_left (ha : 0 < a) (hc : 0 < c) (h₀ : 5 ≤ c * a)
    (he : |c * (d - (1 + z ^ 2))| < a) (hr : |c * (r - logShift z)| < 1)
    (hb : 10 * a + 6 ≤ c * (logShift a - b)) (hz : c * (a - z) ∈ Icc (1 : ℝ) 5) :
    d < 1 + a ^ 2 ∧ b < r := by
  have hp := (mul_le_mul_iff_right₀ hc).mp (hz.2.trans h₀)
  have hn := pos_of_mul_pos_right (zero_lt_one.trans_le hz.1) hc.le
  have hh := gap ha (show a ≤ a + z by linarith only [hp])
    (show a + z ≤ 2 * a + 1 by linarith only [hn]) hz
  have hu := mul_le_mul_of_nonneg_left (logShift_gap
    (show 0 ≤ z by linarith only [hp]) (sub_nonneg.mp hn.le)).2 hc.le
  exact ⟨(mul_lt_mul_iff_right₀ hc).mp (by linarith only [hh.1, (abs_lt.mp he).2]),
    (mul_lt_mul_iff_right₀ hc).mp (by linarith only [hh.2, hu, (abs_lt.mp hr).1, hb])⟩

theorem split_right (ha : 0 < a) (hc : 0 < c) (h₀ : 5 ≤ c)
    (he : |c * (d - (1 + z ^ 2))| < a) (hr : |c * (r - logShift z)| < 1)
    (hb : 10 * a + 6 ≤ c * (b - logShift a)) (hz : c * (z - a) ∈ Icc (1 : ℝ) 5) :
    1 + a ^ 2 < d ∧ r < b := by
  have hp := (mul_le_mul_iff_right₀ hc).mp (hz.2.trans (h₀.trans_eq (mul_one c).symm))
  have hn := pos_of_mul_pos_right (zero_lt_one.trans_le hz.1) hc.le
  have hh := gap ha (show a ≤ z + a by linarith only [hn, ha])
    (show z + a ≤ 2 * a + 1 by linarith only [hp]) hz
  have hu := mul_le_mul_of_nonneg_left (logShift_gap ha.le (sub_nonneg.mp hn.le)).2 hc.le
  exact ⟨(mul_lt_mul_iff_right₀ hc).mp (by linarith only [hh.1, (abs_lt.mp he).1]),
    (mul_lt_mul_iff_right₀ hc).mp (by linarith only [hh.2, hu, (abs_lt.mp hr).2, hb])⟩

end Rati.SLT.DiscountProbe.Local
