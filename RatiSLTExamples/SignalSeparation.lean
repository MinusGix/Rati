/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.BandFit

/-!
# Separating nonzero signals at an unknown decay speed

Divide the candidate predictor by the true one. Writing z for the
ratio at age n and s for the log distance from n, the ratio is
z exp(-d s). A small discrepancy throughout both windows requires
both z close to one and the speed difference d small on the scale
of the window width T. This works for either sign of d.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Set

def deviation (z D : ℝ) := min 1 (max |z - 1| |D|)

theorem deviation_mem (z D : ℝ) : deviation z D ∈ Icc (0 : ℝ) 1 :=
  ⟨le_min zero_le_one ((abs_nonneg _).trans (le_max_left _ _)), min_le_left _ _⟩

variable {z D r s t : ℝ}

private theorem jump (hr : 0 ≤ r) (hs : r ≤ 1 / 16) (hl : 1 - r < s)
    (hu : s * Real.exp D < 1 + r) :
    D < 4 * r ∧ Real.exp D - 1 < 4 * r := by
  have he : Real.exp D - 1 < 4 * r := by
    by_contra! h
    have hm := mul_le_mul (show 1 + 4*r ≤ Real.exp D by linarith)
      hl.le (by linarith) (Real.exp_pos _).le
    linarith only [hm, hu, mul_le_mul_of_nonneg_right hs hr, hr]
  exact ⟨by linarith only [Real.add_one_le_exp D, he], he⟩

private theorem impossible (he : deviation z D = 16 * r)
    (hz : |z - 1| < 16 * r) (hd : |D| < 16 * r) : False :=
  (not_lt_of_ge (he.symm.le.trans (min_le_right _ _))) (max_lt hz hd)

private theorem decreasing (hz : 0 ≤ z) (hd : 0 ≤ D) (he : deviation z D = 16 * r) :
    1 + r ≤ z * Real.exp (-D) ∨ z * Real.exp (-(2 * D)) ≤ 1 - r := by
  have hr : 0 ≤ r := by linarith only [he, (deviation_mem z D).1]
  have hs : r ≤ 1 / 16 := by linarith only [he, (deviation_mem z D).2]
  by_contra! h
  have hh : z * Real.exp (-(2 * D)) * Real.exp D = z * Real.exp (-D) := by
    rw [mul_assoc, ← Real.exp_add, show -(2 * D) + D = -D by ring]
  obtain ⟨hl, hu⟩ := jump hr hs h.2 (hh.trans_lt h.1)
  have hp := Real.exp_le_one_iff.mpr (show -(2*D) ≤ 0 by linarith)
  have h₁ := mul_le_of_le_one_right hz hp
  have h₂ := mul_le_mul h.1.le (show Real.exp D ≤ 1 + 4*r by linarith)
    (Real.exp_pos _).le (by linarith)
  rw [mul_assoc, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one] at h₂
  exact impossible he (abs_lt.mpr ⟨by linarith only [h.2, h₁, hr],
    by linarith only [h₂, mul_le_mul_of_nonneg_right hs hr, hr, hl, hd]⟩)
    (by rw [abs_of_nonneg hd]; linarith)

private theorem increasing (hz : 0 ≤ z) (hd : D ≤ 0) (he : deviation z D = 16 * r) :
    z * Real.exp (-D) ≤ 1 - r ∨ 1 + r ≤ z * Real.exp (-(2 * D)) := by
  have hr : 0 ≤ r := by linarith only [he, (deviation_mem z D).1]
  have hs : r ≤ 1 / 16 := by linarith only [he, (deviation_mem z D).2]
  by_contra! h
  have hh : z * Real.exp (-D) * Real.exp (-D) = z * Real.exp (-(2 * D)) := by
    rw [mul_assoc, ← Real.exp_add, show -D + -D = -(2 * D) by ring]
  obtain ⟨hl, hu⟩ := jump hr hs h.1 (hh.trans_lt h.2)
  have hp := Real.one_le_exp_iff.mpr (show 0 ≤ -(2*D) by linarith)
  have h₁ := (le_mul_of_one_le_right hz hp).trans_lt h.2
  have h₂ := mul_le_mul h₁.le (show Real.exp (-D) - 1 ≤ 4*r by linarith)
    (sub_nonneg.mpr (Real.one_le_exp_iff.mpr (neg_nonneg.mpr hd))) (by linarith)
  exact impossible he (abs_lt.mpr ⟨by
    linarith only [h.1, h₂, mul_le_mul_of_nonneg_right hs hr, hr], by linarith⟩)
    (by rw [abs_of_nonpos hd]; linarith)

/-- At least one of the two windows has a common direction of error. -/
theorem ratio_split (z D : ℝ) :
    let r := deviation z D / 16
    (∀ s ∈ Icc (min 0 D) (max 0 D), 1 + r ≤ z * Real.exp (-s)) ∨
    (∀ s ∈ Icc (min 0 D) (max 0 D), z * Real.exp (-s) ≤ 1 - r) ∨
    (∀ s ∈ Icc (min (2*D) (3*D)) (max (2*D) (3*D)), 1 + r ≤ z * Real.exp (-s)) ∨
    (∀ s ∈ Icc (min (2*D) (3*D)) (max (2*D) (3*D)), z * Real.exp (-s) ≤ 1 - r) := by
  intro r
  have he : deviation z D = 16 * r := by unfold r; ring
  rcases le_total z 0 with hz | hz
  · exact Or.inr (Or.inl (fun s _ => (mul_nonpos_of_nonpos_of_nonneg hz
      (Real.exp_pos _).le).trans (by linarith only [he, (deviation_mem z D).2])))
  have hm : Antitone (fun s => z * Real.exp (-s)) := fun _ _ h =>
    mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr (neg_le_neg h)) hz
  rcases le_total 0 D with hd | hd
  · rcases decreasing hz hd he with h | h
    · exact Or.inl fun s hs => h.trans (hm (hs.2.trans_eq (max_eq_right hd)))
    · exact Or.inr (Or.inr (Or.inr fun s hs =>
        (hm ((min_eq_left (by linarith : 2*D ≤ 3*D)).symm.trans_le hs.1)).trans h))
  · rcases increasing hz hd he with h | h
    · exact Or.inr (Or.inl fun s hs => (hm ((min_eq_right hd).symm.trans_le hs.1)).trans h)
    · exact Or.inr (Or.inr (Or.inl fun s hs =>
        h.trans (hm (hs.2.trans_eq (max_eq_left (by linarith))))))

end Rati.SLT.DiscountProbe.Ages.SpeedBand
