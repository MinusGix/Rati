/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.BinaryBalance
import Rati.Learning.ClassifierError

/-!
# Estimate a frequency through heterogeneous binary-input channels

Score each received answer using its own known channel. Estimate
a frequency from the sum of those scores and the total strength of
the corresponding group. The tail bound is exponential in that
strength, regardless of how many zero-strength links are present.
-/

noncomputable section
namespace Rati.Learning.BinaryLink
open Filter Set
open scoped Topology

open Real

variable {Y I : Type*} [Fintype Y] {N : ℕ}

theorem tilt (K : Channel Bool Y ℝ) (p : ProbDist Bool ℝ) {t : ℝ} (ht : |t| ≤ 1) :
    (p.bind K.kernel).expect (fun y => exp (t * score K y)) ≤
      exp ((t * (2 * p true - 1) + 2 * t ^ 2) * strength K) := by
  have small (y : Y) : |1 * (t * score K y)| ≤ 1 := by
    rw [one_mul, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) ht).trans (score_bound K y)
  have first : (p.bind K.kernel).expect (fun y => t * score K y) =
      t * ((2 * p true - 1) * strength K) := by
    rw [ProbDist.expect_const_mul, expect_score]
  have second : (p.bind K.kernel).expect (fun y => (t * score K y)^2) ≤
      t ^ 2 * (2 * strength K) := by
    simp only [mul_pow, ProbDist.expect_const_mul]
    exact mul_le_mul_of_nonneg_left (score_moment _ _) (sq_nonneg _)
  have u := (p.bind K.kernel).moment _ zero_le_one small first.le second
  simp only [one_mul, one_pow] at u
  convert u using 2
  ring

variable [DecidableEq I] (K : Fin N → Channel Bool Y ℝ) (q : Fin N → I)
    (p : I → ProbDist Bool ℝ)

def receive := ProbDist.pi fun i => (p (q i)).bind (K i).kernel

def count (w : Fin N → Y) (a : I) := ∑ i, if q i = a then score (K i) (w i) else 0

def estimate (w : Fin N → Y) (a : I) := (1 + count K q w a / load K q a) / 2

variable (a : I)

theorem group_moment {t : ℝ} (ht : |t| ≤ 1) :
    (receive K q p).expect (fun w => exp (t * count K q w a)) ≤
      exp ((t * (2 * p a true - 1) + 2 * t ^ 2) * load K q a) := by
  unfold receive count load
  simp only [Finset.mul_sum, Real.exp_sum]
  rw [ProbDist.expect_pi_prod _ (fun i (y : Y) =>
    exp (t * if q i = a then score (K i) y else 0))]
  apply Finset.prod_le_prod₀
  · intro i _
    exact Finset.sum_nonneg fun y _ => mul_nonneg (ProbDist.nonneg _ _) (exp_pos _).le
  intro i _
  by_cases e : q i = a
  · simp only [e, ite_true]
    exact tilt _ _ ht
  simp [e, ProbDist.expect_const]

/-- Apply either sign of the tilt. -/
theorem one_tail {r t : ℝ} (ht : |t| ≤ 1) (e : t ^ 2 = r ^ 2 / 4) :
    (receive K q p).chance (fun w =>
      r ^ 2 * load K q a ≤ t * (count K q w a - (2 * p a true - 1) * load K q a)) ≤
      exp (-r ^ 2 * load K q a / 2) := by
  let b := (r ^ 2 + t * (2 * p a true - 1)) * load K q a
  apply le_of_mul_le_mul_right _ (exp_pos b)
  rw [ProbDist.chance, ← ProbDist.expect_mul_const, ← exp_add]
  have eq : -r ^ 2 * load K q a / 2 + b =
      (t * (2 * p a true - 1) + 2 * t ^ 2) * load K q a := by
    rw [e]
    unfold b
    ring
  rw [eq]
  refine le_trans ?_ (group_moment K q p a ht)
  apply ProbDist.expect_mono
  intro w
  split
  · next h =>
      rw [one_mul, exp_le_exp]
      unfold b
      linarith only [h]
  rw [zero_mul]
  exact (exp_pos _).le

theorem tail {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hl : 0 < load K q a) :
    (receive K q p).chance (fun w => r ≤ |estimate K q w a - p a true|) ≤
      2 * exp (-r ^ 2 * load K q a / 2) := by
  have h : |r / 2| ≤ 1 := by rw [abs_of_pos (half_pos hr.1)]; linarith [hr.2]
  have hi := one_tail K q p a (r := r) h (by ring)
  have lo := one_tail K q p a (r := r) (show |-(r / 2)| ≤ 1 by rwa [abs_neg]) (by ring)
  rw [two_mul]
  refine le_trans (ProbDist.chance_mono _ ?_) ((ProbDist.chance_or _ _ _).trans (add_le_add hi lo))
  intro w hw
  rw [estimate, le_abs] at hw
  rcases hw with u | u
  · left
    have b := mul_le_mul_of_nonneg_right u hl.le
    field_simp at b
    linarith only [mul_le_mul_of_nonneg_left b hr.1.le]
  right
  have b := mul_le_mul_of_nonneg_right u hl.le
  field_simp at b
  linarith only [mul_le_mul_of_nonneg_left b hr.1.le]

/-- Uniform accuracy of the full table. It need not be normalized. -/
theorem table_tail [Fintype I] {r L : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) (hL : 0 < L)
    (h : ∀ i, L ≤ load K q i) :
    (receive K q p).chance (fun w => r ≤ dist (estimate K q w) (fun i => p i true)) ≤
      Fintype.card I * (2 * exp (-r ^ 2 * L / 2)) := by
  let bad (i : I) (w : Fin N → Y) := r ≤ |estimate K q w i - p i true|
  refine le_trans ?_ (((receive K q p).chance_union bad).trans ?_)
  · apply ProbDist.chance_mono
    intro w hw
    by_contra! g
    refine hw.not_gt ((dist_pi_lt_iff hr.1).mpr fun i => ?_)
    rw [Real.dist_eq]
    exact lt_of_not_ge (g i)
  have b (i : I) : (receive K q p).chance (bad i) ≤ 2 * exp (-r ^ 2 * L / 2) := by
    refine (tail K q p i hr (hL.trans_le (h i))).trans ?_
    gcongr 2 * exp (?_ / 2)
    exact mul_le_mul_of_nonpos_left (h i) (neg_nonpos.mpr (sq_nonneg _))
  simpa only [Finset.sum_const, Finset.card_univ, nsmul_eq_mul] using
    Finset.sum_le_sum (s := Finset.univ) (fun i _ => b i)

theorem enough [Fintype I] {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) {L : ℕ} (hL : 0 < L)
    (h : ∀ i, (L : ℝ) ≤ load K q i) :
    (receive K q p).chance (fun w => r ≤ dist (estimate K q w) (fun i => p i true)) ≤
      Classification.errorBound I L r := by
  refine (table_tail K q p hr (Nat.cast_pos.mpr hL) h).trans ?_
  unfold Classification.errorBound
  gcongr _ * (2 * exp ?_)
  nlinarith only [mul_nonneg (Nat.cast_nonneg (α := ℝ) L) (sq_nonneg r)]

end Rati.Learning.BinaryLink
