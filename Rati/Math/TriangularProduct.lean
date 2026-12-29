/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Rati.Math.Triangular

/-! # A product bound for triangular discrimination

The extra terms are signed and sum to zero over independent
outcomes. Retaining them is essential to a dimension-free bound.
-/

public section
noncomputable section
namespace Rati.Math.Triangular
open Set Real

variable {u v x y : ℝ}

theorem vote_balance (hu : 0 ≤ u) (hv : 0 ≤ v) :
    (u + v) * vote u v = u - v := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · rw [← h, zero_mul]
    linarith
  exact mul_div_cancel₀ _ h.ne'

theorem vote_square (hu : 0 ≤ u) (hv : 0 ≤ v) :
    term u v = (u + v) * vote u v ^ 2 := by
  rw [sq, ← mul_assoc, vote_balance hu hv, vote, ← mul_div_assoc, ← sq, term]

private def bound (s t : ℝ) := s^2 + t^2 + s*t * ((1-s^2) + (1-t^2))

private theorem basic {s t : ℝ} (hs : s ∈ Icc (-1 : ℝ) 1) (ht : t ∈ Icc (-1 : ℝ) 1) :
    0 ≤ bound s t ∧ (s + t)^2 ≤ (1+s*t) * bound s t := by
  have h : 0 ≤ (1-s^2) + (1-t^2) := by
    linarith only [mul_nonneg (sub_nonneg.mpr hs.2) (sub_nonneg.mpr hs.1),
      mul_nonneg (sub_nonneg.mpr ht.2) (sub_nonneg.mpr ht.1)]
  unfold bound
  constructor
  · rcases le_total 0 (s*t) with hst | hst
    · exact add_nonneg (by positivity) (mul_nonneg hst h)
    linarith only [sq_nonneg (s+t), mul_nonpos_of_nonpos_of_nonneg hst
      (add_nonneg (sq_nonneg s) (sq_nonneg t))]
  linarith only [mul_nonneg (sq_nonneg (s*t)) h]

def remainder (u v : ℝ) := (u - v) * (1 - vote u v ^ 2)

theorem term_product (hu : 0 ≤ u) (hv : 0 ≤ v) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    term (u*x) (v*y) ≤
      ((x+y) * term u v + (u+v) * term x y +
        (x-y) * remainder u v + (u-v) * remainder x y) / 2 := by
  let d := (u+v)*(x+y)/2
  let s := vote u v
  let t := vote x y
  have hd : 0 ≤ d := by unfold d; positivity
  have h := basic (vote_mem hu hv) (vote_mem hx hy)
  have he : u*x + v*y = d * (1+s*t) := by
    have H := congrArg₂ (· * ·) (vote_balance hu hv) (vote_balance hx hy)
    unfold d s t
    linarith only [H]
  have he' : u*x - v*y = d * (s+t) := by
    unfold d s t
    linarith only [congrArg (fun z => z * (x+y)) (vote_balance hu hv),
      congrArg (fun z => z * (u+v)) (vote_balance hx hy)]
  refine le_trans (b := d * bound s t) ?_ (le_of_eq ?_)
  · rcases (add_nonneg (mul_nonneg hu hx) (mul_nonneg hv hy)).eq_or_lt with hz | hz
    · rw [term, ← hz, div_zero]
      exact mul_nonneg hd h.1
    rw [term, div_le_iff₀ hz, he, he', mul_pow]
    exact (mul_le_mul_of_nonneg_left h.2 (sq_nonneg d)).trans_eq (by unfold s t; ring)
  unfold s t d bound remainder
  rw [vote_square hu hv, vote_square hx hy, ← vote_balance hu hv, ← vote_balance hx hy]
  ring

/-- At two values, the error of any estimate pays at least the
residual after optimal quadratic scoring. -/
theorem two_value (hu : 0 ≤ u) (hv : 0 ≤ v) (a b z : ℝ) :
    (u + v - term u v) * (a - b)^2 / 4 ≤ u * (z-a)^2 + v * (z-b)^2 := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · rw [show u = 0 by linarith, show v = 0 by linarith]
    simp [term_self]
  unfold term
  field_simp
  linarith only [sq_nonneg (u * (z-a) + v * (z-b))]

end Rati.Math.Triangular
