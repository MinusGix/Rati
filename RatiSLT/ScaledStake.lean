/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RootDisplacement
import RatiSLT.CrossoverLog

/-! # The log stake at prices of vanishing resolution cost

The raw square roots can differ by an unbounded amount.
After weighting by the price of a statistical resolution,
the error is bounded by the square root of that price.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Filter Asymptotics
open scoped Topology

variable {A B J k K L x w U c a b r s m t : ℝ}
variable {y e p V : ℝ} {R M S T : ℕ → ℝ}

theorem scaled_log_bounds (hb : 1 < B) (hs : 0 < s) (hk : s ≤ k) :
    2 * log (1 + k / s * √B) ∈ Icc (log B) (log B + 2 * (k / s)) := by
  have ht := zero_lt_one.trans hb
  have hu : 1 ≤ √B := by simpa using sqrt_le_sqrt hb.le
  have hq : 1 ≤ k / s := (one_le_div hs).mpr hk
  have hx := le_mul_of_one_le_left (sqrt_nonneg B) hq
  have ha := (sqrt_pos.mpr ht).trans_le hx
  have he := log_le_log (sqrt_pos.mpr ht) (hx.trans
    (le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1)))
  rw [log_sqrt ht.le] at he
  refine ⟨by linarith only [he], ?_⟩
  have h : 1 + k / s * √B ≤ √B * (1 + k / s) := by linarith only [hu]
  have hh := log_le_log (by positivity) h
  have hv := zero_lt_one.trans_le hq
  rw [log_mul (by positivity) (by positivity), log_sqrt ht.le] at hh
  linarith only [hh, log_le_sub_one_of_pos (by positivity : 0 < 1 + k / s)]

theorem scaled_log_error (hb : 1 < B) (hs : 0 < s) (hk : s ≤ k)
    (ht : t ∈ Icc (0 : ℝ) s) :
    |t * √(2 * log (1 + k / s * √B)) - t * √(log B)| ≤ √(2 * k * s) := by
  have hh := scaled_log_bounds hb hs hk
  have hl := (log_pos hb).le
  have he := root_change (hl.trans hh.1) hl
  rw [abs_of_nonneg (sub_nonneg.mpr hh.1)] at he
  rw [← mul_sub, abs_mul, abs_of_nonneg ht.1]
  refine (mul_le_mul ht.2 he (abs_nonneg _) hs.le).trans ?_
  refine (mul_le_mul_of_nonneg_left (sqrt_le_sqrt
    (show 2 * log (1 + k / s * √B) - log B ≤ 2 * (k / s) by linarith only [hh.2])) hs.le).trans ?_
  conv_lhs => lhs; rw [← sqrt_sq hs.le]
  rw [← sqrt_mul (sq_nonneg _)]
  exact le_of_eq (congrArg Real.sqrt (by field_simp))

theorem resolution_to_fisher (hb : 0 < B) (hj : 4 * B ≤ J) (hc : 0 ≤ c) :
    (1 + c) / √J ∈ Icc (0 : ℝ) ((1 + c) / √B) := by
  have he : B ≤ J := by linarith
  exact ⟨by positivity, div_le_div_of_nonneg_left (by positivity) (sqrt_pos.mpr hb)
    (sqrt_le_sqrt he)⟩

end Rati.SLT.Switch
