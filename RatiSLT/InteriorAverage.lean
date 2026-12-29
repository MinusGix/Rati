/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.InteriorTransfer
import RatiSLT.LeftError

/-! # The average interior error of an optimal rule

When the information radius is smaller than the target cutoff,
use the weighted risk there. When it is larger, transfer from
the endpoint controls the whole interval up to that radius.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {B k L U t w z r a b c K T : ℝ} {x y : unitInterval} {f : A → Bool}

def leftConstant (k L : ℝ) := max (4 + ruleConstant k ^ 2 / 2) (2 * (1 + insideCost k L))

theorem leftConstant_pos (k L : ℝ) : 0 < leftConstant k L :=
  lt_of_lt_of_le (by positivity) (le_max_left _ _)

theorem Geometry.interior_average (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U) (hx : AtRadius P U x)
    (he : divergence P x = U) (hw : 0 < w) (ht : w ≤ x.val) (hz : 1 ≤ B * x.val ^ 2) :
    √B * leftError P f x.val ≤ 2 * (1 + insideCost k L) := by
  have h₀ : 0 ≤ insideCost k L := by unfold insideCost; positivity
  refine reciprocal_integral x.property.1 (sqrt_pos.mpr hb) _ (miss_at h.continuous f)
    (fun _ _ => ⟨miss_nonneg _ _, miss_le_one _ _⟩) ?_ h₀
  intro y hy
  have hy' : y ∈ Icc (0 : ℝ) 1 := ⟨hy.1, hy.2.trans x.property.2⟩
  unfold atFraction
  rw [projIcc_of_mem _ hy']
  rcases hy.2.eq_or_lt with hxy|hxy
  · rw [sub_eq_zero.mpr hxy.symm, mul_zero, zero_pow (by decide : 2 ≠ 0), mul_zero]
    exact h₀
  exact h.interior_error hf hb hk hl hu hx he hw ht hz (y := ⟨y, hy'⟩) hxy

theorem Geometry.left_average (h : Geometry P B k L) (hf : Optimal P f B U w)
    (hb : 0 < B) (hk : 0 < k) (hl : 0 < L) (hu : 0 ≤ U) (hx : AtRadius P U x)
    (he : divergence P x = U) (hw : 0 < w) (hw' : w ≤ 1 / 2) :
    √B * leftError P f (max x.val w) ≤ leftConstant k L := by
  rcases le_total x.val w with ht|ht
  · have hh := h.optimal_upper hf hb hk hu hx he hw hw'
    rw [max_eq_right ht, sub_self, mul_zero, zero_add] at hh
    have hs := leftError_weight h.continuous f ⟨hw.le, by linarith⟩ (sqrt_pos.mpr hb)
    rw [sq_sqrt hb.le] at hs
    rw [max_eq_right ht]
    refine le_trans ?_ (le_max_left _ _)
    unfold slab at hs
    linarith only [hs, hh, slab_part P f B w hu]
  rw [max_eq_left ht]
  rcases le_total 1 (B * x.val ^ 2) with hz|hz
  · exact le_trans (h.interior_average hf hb hk hl hu hx he hw ht hz) (le_max_right _ _)
  have ha : √B * x.val ≤ 1 := by
    apply le_of_sq_le_sq _ zero_le_one
    rwa [mul_pow, sq_sqrt hb.le, one_pow]
  refine le_trans (mul_le_mul_of_nonneg_left (leftError_le h.continuous f x.property.1)
    (sqrt_nonneg _)) (ha.trans (le_trans ?_ (le_max_left _ _)))
  linarith only [sq_nonneg (ruleConstant k)]

end Rati.SLT.Switch
