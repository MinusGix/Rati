/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointMoments

/-! # Tilting a binary record toward the pure population

Use a centered affine weight. Its expectation under any
signal is explicit, while at the endpoint both the second
moment and the inverse moment differ from one quadratically.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
variable {L s₀ : ℝ}
variable {t : ℝ}

def signShift (t d : ℝ) (y : Bool) := t * d * (sign y - tanh d)

def signWeight (t d : ℝ) (y : Bool) := 1 + signShift t d y

theorem signShift_expect (t d u : ℝ) :
    (choice u).expect (signShift t d) = t * d * (tanh u - tanh d) := by
  unfold signShift
  rw [ProbDist.expect_const_mul, ProbDist.expect_sub, expect_sign, ProbDist.expect_const]

theorem signWeight_expect (t d u : ℝ) :
    (choice u).expect (signWeight t d) = 1 + t * d * (tanh u - tanh d) := by
  unfold signWeight
  rw [ProbDist.expect_add, ProbDist.expect_const, signShift_expect]

@[simp] theorem signWeight_unit (t d : ℝ) :
    (choice d).expect (signWeight t d) = 1 := by simp [signWeight_expect]

theorem signShift_bound (ht : 0 ≤ t) (y : Bool) :
    |signShift t d y| ≤ t * |d| * 2 := by
  rw [signShift, abs_mul, abs_mul, abs_of_nonneg ht]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have he : |sign y| = 1 := by cases y <;> simp [sign]
  exact (abs_sub _ _).trans (by rw [he]; linarith only [tanh_abs_le_one d])

theorem signWeight_pos (ht : 0 ≤ t) (hu : t * |d| ≤ 1 / 4) (y : Bool) :
    0 < signWeight t d y := by
  unfold signWeight
  linarith only [hu, (abs_le.mp (signShift_bound (d := d) ht y)).1]

private theorem signShift_sq (ht : 0 ≤ t) (d : ℝ) (y : Bool) :
    signShift t d y ^ 2 ≤ 4 * t ^ 2 * d ^ 2 := by
  have hh := sq_le_sq.mpr ((signShift_bound (d := d) ht y).trans (le_abs_self _))
  rw [mul_pow, mul_pow, sq_abs] at hh
  exact hh.trans_eq (by ring)

theorem signWeight_second (ht : 0 ≤ t) (d : ℝ) :
    (choice d).expect (fun y => signWeight t d y ^ 2) ≤ exp (8 * t ^ 2 * d ^ 2) := by
  have hh : ∀ y, signWeight t d y ^ 2 ≤
      8 * t ^ 2 * d ^ 2 + 1 + 2 * signShift t d y := fun y => by
    rw [signWeight]
    linarith only [signShift_sq ht d y, sq_nonneg (signShift t d y)]
  refine ((choice d).expect_mono hh).trans ?_
  rw [ProbDist.expect_add, ProbDist.expect_const, ProbDist.expect_const_mul, signShift_expect,
    sub_self, mul_zero, mul_zero, add_zero]
  exact add_one_le_exp _

theorem signWeight_inverse (ht : 0 ≤ t) (hu : t * |d| ≤ 1 / 4) :
    (choice d).expect (fun y => (signWeight t d y)⁻¹) ≤ exp (8 * t ^ 2 * d ^ 2) := by
  have hh (y) : (signWeight t d y)⁻¹ ≤ 8 * t ^ 2 * d ^ 2 + 1 - signShift t d y := by
    have hl : 1 / 2 ≤ signWeight t d y := by
      unfold signWeight
      linarith only [hu, (abs_le.mp (signShift_bound (d := d) ht y)).1]
    rw [inv_le_iff_one_le_mul₀ (signWeight_pos ht hu y)]
    have he := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ 8 * t ^ 2 * d ^ 2)
    unfold signWeight at *
    linarith only [he, signShift_sq ht d y]
  refine ((choice d).expect_mono hh).trans ?_
  rw [ProbDist.expect_sub, ProbDist.expect_const, signShift_expect, sub_self, mul_zero, sub_zero]
  exact add_one_le_exp _

end Rati.SLT.DiscountProbe.FreshPanel
