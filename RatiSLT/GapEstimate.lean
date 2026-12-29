/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryActionBounds
import RatiSLT.WorstPrior

/-! # Decision bounds for an uncertain binary payoff difference

A noisy estimate of the location of an interval contributes its
absolute error to regret, in addition to one quarter of the width.
In the opposite direction, two truths favoring opposite actions
give a lower bound in terms of the overlap of their experiments.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

open BinaryDecision

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y] {u : W → Bool → ℝ}

theorem regret_shift (g t : ℝ) {p : ℝ} (hp : p ∈ Icc (0 : ℝ) 1) :
    regret g p ≤ regret (g + t) p + |t| := by
  have hl := mul_le_of_le_one_right (abs_nonneg t) hp.2
  have hr := mul_le_mul_of_nonneg_right (le_abs_self t) hp.1
  have hh := mul_le_mul_of_nonneg_right (neg_le_abs t) (sub_nonneg.mpr hp.2)
  rw [regret, regret]
  rcases le_total 0 g with h | h
  · rw [max_eq_left h]
    linarith only [le_max_left (g+t) 0, hh, mul_nonneg (abs_nonneg t) hp.1]
  rw [max_eq_right h]
  linarith only [le_max_right (g+t) 0, hl, hr]

variable (P : LawFamily W Y)

theorem worstRisk_le_estimate [Nonempty (ProbabilityMeasure W)]
    (hl : BoundedLoss (actionRegret u)) {r e : ℝ} {l : W → ℝ} {z : Y → ℝ}
    (hr : 0 ≤ r) (h : ∀ w, u w true - u w false ∈ Icc (l w) (l w + r))
    (he : ∀ w, (P.law w).expect (fun y => |z y - l w|) ≤ e) :
    P.worstRisk (actionRegret u) ≤ r / 4 + e := by
  choose p hp hb using fun y => regret_interval (le_add_of_nonneg_right hr : z y ≤ z y + r)
  let d (y) := Choice.draw false true (p y) (hp y)
  refine ciSup_le fun ρ => P.optimalRisk_le_rule (d := d) hl fun w => ?_
  refine le_trans ?_ (add_le_add (le_refl (r / 4)) (he w))
  conv => rhs; lhs; rw [← (P.law w).expect_const (r / 4)]
  rw [← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro y
  rw [binary_mixed_loss]
  refine (regret_shift _ (z y - l w) (hp y)).trans (add_le_add ?_ le_rfl)
  have hi : u w true - u w false + (z y - l w) ∈ Icc (z y) (z y + r) :=
    ⟨by linarith only [(h w).1], by linarith only [(h w).2]⟩
  simpa only [add_sub_cancel_left] using hb y _ hi

theorem prior_two_point [MeasurableSingletonClass W]
    {B : Type*} {L : W → B → ℝ} (hn : ∀ w b, 0 ≤ L w b)
    {v w : W} {r : ℝ} (h : ∀ b, r ≤ L v b + L w b) (d : Y → B) :
    r * (1 - tvDist (P.law v) (P.law w)) / 2 ≤
      P.policyRisk (listPrior (fun b : Bool => if b then v else w) : Measure W) L d := by
  rw [policyRisk, listPrior_integral, Fintype.card_bool, Fintype.sum_bool]
  simp only [Bool.false_eq_true, ↓reduceIte, Nat.cast_ofNat]
  have ht := two_point_loss (P.law v) (P.law w)
    (fun y => hn v (d y)) (fun y => hn w (d y)) (fun y => h (d y))
  linarith only [ht]

theorem worstRisk_two_point [MeasurableSingletonClass W]
    {B : Type*} [Fintype B] [Nonempty B] {L : W → B → ℝ}
    (hl : BoundedLoss L) {v w : W} {r : ℝ} (h : ∀ b, r ≤ L v b + L w b) :
    r * (1 - tvDist (P.law v) (P.law w)) / 2 ≤ P.worstRisk L :=
  (P.prior_two_point hl.nonneg h _).trans (P.le_worstRisk hl
    (listPrior (fun b : Bool => if b then v else w) : Measure W))

theorem worstRisk_opposite [MeasurableSingletonClass W]
    (hl : BoundedLoss (actionRegret u)) {v w : W} {r : ℝ}
    (hv : r ≤ u v true - u v false) (hw : r ≤ u w false - u w true) :
    r * (1 - tvDist (P.law v) (P.law w)) / 2 ≤ P.worstRisk (actionRegret u) := by
  refine P.worstRisk_two_point hl fun b => ?_
  cases b
  · exact hv.trans ((sub_le_sub_right (le_finMax (u v) true) _).trans
       (le_add_of_nonneg_right (hl.nonneg w false)))
  exact hw.trans ((sub_le_sub_right (le_finMax (u w) false) _).trans
    (le_add_of_nonneg_left (hl.nonneg v true)))

end Rati.SLT.LawFamily
