/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelDirection

/-! # A single threshold test along an affine segment

The statistic and decision depend on the switch point. The
exponential moment used to analyze them can be optimized separately
at every possible true mixture weight, on either side of the switch.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W}
    [TopologicalSpace W] {M : Mixtures W} {u v w : ℝ}

/-- Normalized regret. Action true favors the left endpoint. -/
def cutLoss (u v : ℝ) (b : Bool) := if b then max (u - v) 0 else max (v - u) 0

theorem cutLoss_nonneg (u v : ℝ) (b : Bool) : 0 ≤ cutLoss u v b := by
  unfold cutLoss
  split <;> exact le_max_right _ _

theorem cutLoss_exp (u v z a : ℝ) :
    cutLoss u v (decide (a ≤ z)) ≤ |u - v| * exp ((u - v) / 2 * (z - a)) := by
  have hn := mul_nonneg (abs_nonneg (u - v)) (exp_pos ((u - v) / 2 * (z - a))).le
  by_cases h : a ≤ z
  · simp only [cutLoss, decide_eq_true h, ↓reduceIte]
    refine max_le ?_ hn
    rcases le_total u v with h'|h'
    · exact (sub_nonpos.mpr h').trans hn
    exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_exp_iff.mpr
      (mul_nonneg (div_nonneg (sub_nonneg.mpr h') zero_le_two) (sub_nonneg.mpr h))))
  simp only [cutLoss, decide_eq_false h, Bool.false_eq_true, ↓reduceIte]
  refine max_le ?_ hn
  rcases le_total v u with h'|h'
  · exact (sub_nonpos.mpr h').trans hn
  rw [abs_sub_comm]
  exact (le_abs_self _).trans (le_mul_of_one_le_right (abs_nonneg _) (one_le_exp_iff.mpr
    (mul_nonneg_of_nonpos_of_nonpos (div_nonpos_of_nonpos_of_nonneg
      (sub_nonpos.mpr h') zero_le_two) (sub_nonpos.mpr (le_of_not_ge h)))))

variable [DecidableEq I]

theorem segment_threshold (N : I → ℕ) (x y : W)
    (h : AffineLaws M p) (hv : v ∈ Icc (0 : ℝ) 1) :
    ∃ f : Data N Y → Bool, ∀ u ∈ Icc (0 : ℝ) 1,
      (joint N p (M.mix x y u)).expect (fun w => cutLoss u v (f w)) ≤
        |u - v| * exp (-(separation N p x y / 4) * (u - v) ^ 2) := by
  let s := panelVote N p x y
  let a := linear s (counts N p (M.mix x y v))
  refine ⟨fun w => decide (a ≤ total N s w), fun u hu => ?_⟩
  let t := (u - v) / 2
  have ht : |t| ≤ 1 := by
    unfold t
    rw [abs_le]
    constructor <;> linarith only [hu.1, hu.2, hv.1, hv.2]
  let q := joint N p (M.mix x y u)
  have hh := total_tilt N p (M.mix x y u) (s := s) panelVote_mem ht
  refine (q.expect_mono (fun z => cutLoss_exp u v (total N s z) a)).trans ?_
  simp only [mul_sub, exp_sub, ProbDist.expect_const_mul, div_eq_mul_inv _ (exp _),
    ProbDist.expect_mul_const]
  rw [← div_eq_mul_inv]
  refine mul_le_mul_of_nonneg_left ((div_le_div_of_nonneg_right hh (exp_pos _).le).trans ?_)
    (abs_nonneg _)
  rw [← exp_sub, exp_le_exp]
  have hs := panelVote_shift (N := N) (x := x) (y := y) h hu hv
  have hq := panelVote_second (N := N) (x := x) (y := y) h hu
  unfold t a s
  linarith only [congrArg (fun r => (u - v) / 2 * r) hs,
    mul_le_mul_of_nonneg_left hq (sq_nonneg ((u - v) / 2))]

end Rati.SLT.LawFamily
