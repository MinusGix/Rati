/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogShiftModulus
import RatiSLT.ReportFrequency
import RatiSLT.LatentPrice

/-! # Comparing two prices calibrated to the same score cutoff

Away from a shrinking band the direct cost, the latent cost and
the absolute score agree strictly. The error bound does not depend
on which cutoff is requested.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Real Set Filter
open scoped Topology
variable {x y z a b : ℝ}
open NormalBand Rati.Learning
variable {c d r : ℝ}

/-- A tie counts as a failure to classify the score strictly. -/
def Aligned (x d r a : ℝ) :=
  (x < a ∧ d < 1 + a ^ 2 ∧ r < logShift a) ∨
    (a < x ∧ 1 + a ^ 2 < d ∧ logShift a < r)

private theorem separation (hc : 1 ≤ c) (hx : 0 ≤ x) (hy : x + 1 / (4 * c) ≤ y)
    (hb : 1 + y ^ 2 ≤ 10 * c) :
    1 / (160 * c ^ 3) ≤ logShift y - logShift x ∧
      1 / (160 * c ^ 3) ≤ y ^ 2 - x ^ 2 := by
  have hp := zero_lt_one.trans_le hc
  have hxy := (le_add_of_nonneg_right (by positivity : 0 ≤ 1 / (4 * c))).trans hy
  have hg := logShift_gap hx hxy
  have h₁ : (1 / (4 * c)) ^ 2 ≤ y ^ 2 - x ^ 2 := by
    nlinarith only [pow_le_pow_left₀ (by positivity) hy 2,
      mul_nonneg hx (show 0 ≤ 1 / (4 * c) by positivity)]
  have h₂ : 0 ≤ logShift y - logShift x :=
    sub_nonneg.mpr (logShift_report.mono hx (hx.trans hxy) hxy)
  have hh : 1 / (160 * c ^ 3) ≤ logShift y - logShift x := by
    rw [← mul_le_mul_iff_right₀ (by positivity : 0 < 10 * c)]
    refine le_trans ?_ (h₁.trans (hg.1.trans (mul_le_mul_of_nonneg_right hb h₂)))
    exact le_of_eq (by field_simp; norm_num)
  exact ⟨hh, hh.trans hg.2⟩

theorem aligned_of_far (hc : 1 ≤ c) (hx : 0 ≤ x) (hx' : x ^ 2 ≤ 3 * c)
    (hd : |d - (1 + x ^ 2)| < 1 / (160 * c ^ 3)) (hr : |r - logShift x| < 1 / (160 * c ^ 3))
    (ha : 0 ≤ a) (he : 1 / (4 * c) < |x - a|) : Aligned x d r a := by
  have hp := zero_lt_one.trans_le hc
  have hu : 0 < 1 / (4 * c) := by positivity
  rw [abs_lt] at hd hr
  rcases lt_abs.mp he with h | h
  · have hh := separation hc ha (show a + 1 / (4 * c) ≤ x by linarith only [h])
      (by linarith only [hx', hc])
    exact Or.inr ⟨by linarith only [h, hu], by linarith only [hh.2, hd.1],
      by linarith only [hh.1, hr.1]⟩
  have hy : 1 / (4 * c) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith only [hc])
  have hb : 1 + (x + 1 / (4 * c)) ^ 2 ≤ 10 * c := by
    have hv := pow_le_pow_left₀ (add_nonneg hx hu.le) (add_le_add_right hy x) 2
    nlinarith only [hv, sq_nonneg (x - 1), hx', hc]
  have hh := separation hc hx le_rfl hb
  have hl : x + 1 / (4 * c) ≤ a := by linarith only [h]
  have h₁ := logShift_report.mono (add_nonneg hx hu.le) ha hl
  have h₂ := pow_le_pow_left₀ (add_nonneg hx hu.le) hl 2
  exact Or.inl ⟨by linarith only [h, hu], by linarith only [hh.2, hd.2, h₂],
    by linarith only [hh.1, hr.2, h₁]⟩

end Rati.SLT.DiscountProbe.Local
