/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InversePrice

/-! # Margins for two perturbed prices

A strict decision with more than one scaled unit of slack is
unchanged by every perturbation of at most one unit. The factor
of a in the bound reflects the zero slope at the origin.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Real Set Filter NormalBand
open scoped Topology
variable {a b c d r x z : ℝ}
variable {u v : ℝ}

/-- One unit of slack in both normalized prices. -/
def Clear (c x d r a : ℝ) :=
  (x < a ∧ c * (d - (1 + a ^ 2)) < -1 ∧ c * (r - logShift a) < -1) ∨
    (a < x ∧ 1 < c * (d - (1 + a ^ 2)) ∧ 1 < c * (r - logShift a))

theorem Clear.agree (h : Clear c x d r a) (hc : 0 < c)
    (hu : |c * (u - (1 + a ^ 2))| ≤ 1) (hv : |c * (v - logShift a)| ≤ 1) :
    (x < a ∧ d < u ∧ r < v) ∨ (a < x ∧ u < d ∧ v < r) := by
  rcases h with ⟨hh, hd, hr⟩ | ⟨hh, hd, hr⟩
  · exact Or.inl ⟨hh,
      (mul_lt_mul_iff_right₀ hc).mp (by linarith only [hd, (abs_le.mp hu).1]),
      (mul_lt_mul_iff_right₀ hc).mp (by linarith only [hr, (abs_le.mp hv).1])⟩
  exact Or.inr ⟨hh,
    (mul_lt_mul_iff_right₀ hc).mp (by linarith only [hd, (abs_le.mp hu).2]),
    (mul_lt_mul_iff_right₀ hc).mp (by linarith only [hr, (abs_le.mp hv).2])⟩

private theorem margin (hc : 0 < c) (hx : 0 ≤ x) (ha : x ≤ a)
    (hh : 2 * (1 + a ^ 2) < c * (a ^ 2 - x ^ 2)) :
    2 < c * (a ^ 2 - x ^ 2) ∧ 2 < c * (logShift a - logShift x) := by
  refine ⟨by linarith only [hh, sq_nonneg a], ?_⟩
  rw [← mul_lt_mul_iff_left₀ (by positivity : 0 < 1 + a ^ 2)]
  exact hh.trans_le ((mul_le_mul_of_nonneg_left (logShift_gap hx ha).1 hc.le).trans_eq (by ring))

theorem clear_of_far (hc : 4 ≤ c) (hx : 0 ≤ x) (ha : 0 ≤ a)
    (hd : |c * (d - (1 + x ^ 2))| < 1) (hr : |c * (r - logShift x)| < 1)
    (hh : 4 * (1 + x ^ 2) < c * a * |x - a|) : Clear c x d r a := by
  have hp : 0 < c := by linarith only [hc]
  rcases lt_trichotomy x a with h | rfl | h
  · rw [abs_of_neg (sub_neg.mpr h)] at hh
    have hu : 2 * (1 + a ^ 2) < c * (a ^ 2 - x ^ 2) := by
      have he := mul_nonneg (mul_nonneg hp.le hx) (sub_nonneg.mpr h.le)
      have hl := mul_le_mul_of_nonneg_right hc (sub_nonneg.mpr (pow_le_pow_left₀ hx h.le 2))
      linarith only [hh, he, hl]
    have he := margin hp hx h.le hu
    exact Or.inl ⟨h, by linarith only [he.1, (abs_lt.mp hd).2],
      by linarith only [he.2, (abs_lt.mp hr).2]⟩
  · rw [sub_self, abs_zero, mul_zero] at hh
    linarith only [hh, sq_nonneg x]
  rw [abs_of_pos (sub_pos.mpr h)] at hh
  have hu : 2 * (1 + x ^ 2) < c * (x ^ 2 - a ^ 2) := by
    have he := mul_nonneg (mul_nonneg hp.le hx) (sub_nonneg.mpr h.le)
    linarith only [hh, he, sq_nonneg x]
  have he := margin hp ha h.le hu
  exact Or.inr ⟨h, by linarith only [he.1, (abs_lt.mp hd).1],
    by linarith only [he.2, (abs_lt.mp hr).1]⟩

end Rati.SLT.DiscountProbe.Local
