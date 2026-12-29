/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EntropyDistance

/-! # Evaluate the correction at the decision switch

A single divergence suffices. Subtract its square root from
the square root of the log stake, take the positive part and
square. Large positive gaps are capped by the exposure.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U : ℝ} {x y : unitInterval}

def gap (B U D : ℝ) := min B (max (√U - √D) 0 ^ 2)

def gapLower (k L : ℝ) := min 1 (k ^ 2 / (4 * L))

def gapUpper (k L : ℝ) := max 36 (4 * L ^ 2 / k)

theorem gapLower_pos (hk : 0 < k) (hl : 0 < L) : 0 < gapLower k L := by
  unfold gapLower
  positivity

theorem gapUpper_pos (k L : ℝ) : 0 < gapUpper k L := by
  unfold gapUpper
  positivity

theorem Geometry.gap_bounds (h : Geometry P B k L) (hb : 0 < B) (hk : 0 < k) (hl : 0 < L)
    (hu : 0 ≤ U) (hx : AtRadius P U x) (hy : y.val ≤ 1 / 3) :
    let E := B * max (x.val - y.val) 0 ^ 2
    gapLower k L * E ≤ gap B U (divergence P y) ∧
      gap B U (divergence P y) ≤ gapUpper k L * E := by
  have h₁ : y.val < 1 / 2 := by linarith
  dsimp only
  rcases le_or_gt x.val y.val with ht|ht
  · have he := h.radius_unique hb hk hx (h.radius_spec hu)
    have ht' := ht
    rw [he] at ht'
    have ha := (h.radius_comparison hb hk hu h₁).mp ht'
    unfold gap
    simp only [max_eq_right (sub_nonpos.mpr ht), max_eq_right
      (sub_nonpos.mpr (sqrt_le_sqrt ha)), zero_pow (by decide : 2 ≠ 0),
      mul_zero, min_eq_right hb.le, le_refl, and_self]
  have hh := h.sqrt_distance hb hk hl ht hx.half
  have he := sqrt_le_sqrt ((h.strict hb hk ht hx.half).le.trans hx.cost)
  have he' := sqrt_le_sqrt (h.strict hb hk ht hx.half).le
  rw [gap, max_eq_left (sub_nonneg.mpr ht.le), max_eq_left (sub_nonneg.mpr he)]
  have hn := mul_nonneg hb.le (sq_nonneg (x.val - y.val))
  constructor
  · refine le_min ?_ ?_
    · refine le_trans (mul_le_of_le_one_left hn (min_le_left _ _)) ?_
      have ht' : x.val - y.val ≤ 1 := by linarith only [x.property.2, y.property.1]
      exact mul_le_of_le_one_right hb.le
        (by simpa using pow_le_pow_left₀ (sub_nonneg.mpr ht.le) ht' 2)
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hn).trans (hh.1.trans ?_)
    exact pow_le_pow_left₀ (sub_nonneg.mpr he')
      (sub_le_sub (sqrt_le_sqrt hx.cost) le_rfl) 2
  rcases hx.exact_or_cap with heq|heq
  · rw [← heq]
    exact (min_le_right _ _).trans (hh.2.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) hn))
  refine (min_le_left _ _).trans (le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hn))
  have hp : 1 / 6 ≤ x.val - y.val := by linarith
  linarith only [mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by norm_num) hp 2) hb.le]

end Rati.SLT.Switch
