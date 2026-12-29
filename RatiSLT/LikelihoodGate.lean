/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MixtureMoment
import RatiSLT.ThresholdShift

/-! # Protecting the endpoint with a likelihood test

The rule takes the left action if either its original decision
does so or the data fall below the mean log ratio at the design
point. The latter test alone bounds its miss rate at the endpoint.
-/

noncomputable section
namespace Rati.SLT.Switch
open Rati.Learning Rati.Math Real Set LawFamily MeasureTheory

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ}
    {p q : ProbDist A ℝ} {s w : ℝ}

def gate (p q : ProbDist A ℝ) (f : A → Bool) (y : A) : Bool :=
  decide (logRatio p q y < klDiv q p) || f y

theorem gate_endpoint (hp : ∀ y, 0 < p y) (hq : ∀ y, 0 < q y) (hw : 0 ≤ w)
    (f : A → Bool) :
    p.expect (fun y => cutLoss 0 w (gate p q f y)) ≤ w * exp (-klDiv q p) := by
  rw [ProbDist.expect, ← mul_one (w * _), ← q.sum_eq_one, Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  have hn := mul_nonneg (mul_nonneg hw (exp_pos (-klDiv q p)).le) (hq y).le
  cases h : gate p q f y
  · have hh : klDiv q p ≤ logRatio p q y := by
      by_contra! hz
      simp [gate, hz] at h
    have ha := exp_le_exp.mpr hh
    rw [logRatio, exp_log (div_pos (hq y) (hp y)), le_div_iff₀ (hp y)] at ha
    simp only [cutLoss, Bool.false_eq_true, ↓reduceIte, sub_zero, max_eq_left hw]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left ha (mul_nonneg hw (exp_pos _).le))
    rw [exp_neg]
    exact le_of_eq (by field_simp)
  simp only [cutLoss, ↓reduceIte, zero_sub, max_eq_right (neg_nonpos.mpr hw), mul_zero]
  exact hn

theorem gate_loss (p q r : ProbDist A ℝ) (f : A → Bool) (hs : 0 ≤ s) (u t : ℝ) :
    r.expect (fun y => cutLoss u t (gate p q f y)) ≤
      r.expect (fun y => cutLoss u t (f y)) +
      max (u - t) 0 * r.expect (fun y => exp (s * (klDiv q p - logRatio p q y))) := by
  rw [← ProbDist.expect_const_mul, ← ProbDist.expect_add]
  refine r.expect_mono fun y => ?_
  by_cases h : logRatio p q y < klDiv q p
  · simp only [gate, decide_eq_true h, Bool.true_or, cutLoss, ↓reduceIte]
    refine le_add_of_nonneg_of_le (cutLoss_nonneg u t (f y)) ?_
    exact le_mul_of_one_le_right (le_max_right _ _)
      (one_le_exp_iff.mpr (mul_nonneg hs (sub_nonneg.mpr h.le)))
  simp only [gate, decide_eq_false h, Bool.false_or]
  exact le_add_of_nonneg_right (mul_nonneg (le_max_right _ _) (exp_pos _).le)

end Rati.SLT.Switch
