/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogShiftModulus
import RatiSLT.LatentBounds
import RatiSLT.ReportPath

/-! # A global linear approximation to the Gaussian log moment

For u = g'/2, the differential equation gives |u'| ≤ 1.
Thus the approximation error is quadratic uniformly in the center.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Real Set Filter NormalBand
open scoped Topology
variable {a b c d r x z : ℝ}

theorem logSlope_pos (hx : 0 < x) : 0 < logSlope x :=
  pos_of_mul_pos_right (hx.trans_le (logSlope_lower hx.le le_rfl)) (by positivity)

theorem logSlope_neg (x : ℝ) : logSlope (-x) = -logSlope x := by
  have he : logShift ∘ (fun t : ℝ => -t) = logShift := by
    ext t
    rw [Function.comp_apply, ← logShift_report.abs (-t), abs_neg, logShift_report.abs]
  have hh := (logShift_deriv (-x)).comp x (hasDerivAt_id' x).neg
  change HasDerivAt (logShift ∘ (fun t : ℝ => -t)) _ _ at hh
  rw [he] at hh
  linarith only [hh.unique (logShift_deriv x)]

private theorem slope_product (hx : 0 ≤ x) : x * logSlope x ≤ 2 := by
  let F := fun z => mass z * (2 - z * logSlope z)
  have hd (z : ℝ) : HasDerivAt F (mass z * (z - logSlope z)) z := by
    convert (mass_deriv z).fun_mul (((hasDerivAt_id' z).fun_mul
      (logSlope_deriv z)).const_sub 2) using 1
    ring
  have hm : MonotoneOn F (Ici 0) := monotoneOn_of_deriv_nonneg (convex_Ici _)
    (fun z _ => (hd z).continuousAt.continuousWithinAt)
    (fun z _ => (hd z).differentiableAt.differentiableWithinAt)
    (fun z hz => (hd z).deriv.symm ▸ mul_nonneg (mass_pos _).le
      (sub_nonneg.mpr (logSlope_le (interior_subset hz))))
  have he := hm (show (0 : ℝ) ∈ Ici 0 from mem_Ici.mpr le_rfl) hx hx
  have hp : 0 ≤ F 0 := by
    simp only [F, zero_mul, sub_zero]
    exact mul_nonneg (mass_pos _).le zero_le_two
  exact sub_nonneg.mp (nonneg_of_mul_nonneg_right (hp.trans he) (mass_pos _))

theorem logSlope_change (x : ℝ) : |1 - x * logSlope x| ≤ 1 := by
  have he : |x| * logSlope |x| = x * logSlope x := by
    rcases le_total 0 x with h | h
    · rw [abs_of_nonneg h]
    rw [abs_of_nonpos h, logSlope_neg, neg_mul_neg]
  rw [← he, abs_le]
  exact ⟨by linarith only [slope_product (abs_nonneg x)],
    sub_le_self _ (mul_nonneg (abs_nonneg _) (logSlope_nonneg (abs_nonneg _)))⟩

theorem logSlope_lip (x y : ℝ) : |logSlope x - logSlope y| ≤ |x - y| := by
  have hh := (convex_univ (𝕜 := ℝ) (E := ℝ)).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := logSlope) (f' := fun z => 1 - z * logSlope z) (C := 1)
    (fun z _ => (logSlope_deriv z).hasDerivWithinAt)
    (fun z _ => by rw [Real.norm_eq_abs]; exact logSlope_change z) (mem_univ y) (mem_univ x)
  simpa only [Real.norm_eq_abs, one_mul] using hh

theorem logShift_taylor (a x : ℝ) :
    |logShift x - logShift a - 2 * logSlope a * (x - a)| ≤ 2 * (x - a) ^ 2 := by
  let F := fun z => logShift z - 2 * logSlope a * (z - a)
  have hd (z : ℝ) : HasDerivAt F (2 * (logSlope z - logSlope a)) z := by
    convert (logShift_deriv z).fun_sub (((hasDerivAt_id' z).sub_const a).const_mul
      (2 * logSlope a)) using 1
    ring
  have hb (z) (hz : z ∈ uIcc a x) : ‖2 * (logSlope z - logSlope a)‖ ≤ 2 * |x - a| := by
    rw [Real.norm_eq_abs, abs_mul, abs_of_pos zero_lt_two]
    exact mul_le_mul_of_nonneg_left
      ((logSlope_lip z a).trans (abs_sub_left_of_mem_uIcc hz)) zero_le_two
  have hh := (convex_uIcc (𝕜 := ℝ) a x).norm_image_sub_le_of_norm_hasDerivWithin_le
    (f := F) (f' := fun z => 2 * (logSlope z - logSlope a))
    (fun z _ => (hd z).hasDerivWithinAt) hb left_mem_uIcc right_mem_uIcc
  rw [Real.norm_eq_abs, Real.norm_eq_abs, mul_assoc, abs_mul_abs_self] at hh
  rwa [show logShift x - logShift a - 2 * logSlope a * (x - a) = F x - F a by unfold F; ring,
    sq]

end Rati.SLT.DiscountProbe.Local
