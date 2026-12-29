/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.FiniteSample

/-! # One-step Hellinger loss and two auxiliary bets

Write t for the square root of a likelihood ratio. Its mean shortfall
from one is the squared Hellinger distance. The control bet pays
for large realized changes. The hedge dominates the inverse of t
on the region t ≥ 1/2. Both cost only a constant multiple of the
squared Hellinger distance above par.
-/

noncomputable section
namespace Rati.SLT.Hellinger
open Rati.Learning Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι] {p q : ProbDist ι ℝ}

/-- Squared Hellinger distance, normalized to lie in [0,1]. -/
def gap (p q : ProbDist ι ℝ) := 1 - bhattacharyya p q

theorem gap_nonneg (p q : ProbDist ι ℝ) : 0 ≤ gap p q :=
  sub_nonneg.mpr (bhattacharyya_le_one p q)

theorem gap_comm (p q : ProbDist ι ℝ) : gap p q = gap q p := by
  simp only [gap, bhattacharyya, mul_comm]

theorem gap_lt_one [Nonempty ι] (hp : ∀ i, 0 < p i) (hq : ∀ i, 0 < q i) :
    gap p q < 1 := by
  have ha : 0 < bhattacharyya p q :=
    Finset.sum_pos (fun i _ => Real.sqrt_pos.mpr (mul_pos (hp i) (hq i)))
      Finset.univ_nonempty
  exact sub_lt_self _ ha

def root (p q : ProbDist ι ℝ) (i : ι) := Real.sqrt (q i / p i)

theorem root_pos {i : ι} (hp : 0 < p i) (hq : 0 < q i) : 0 < root p q i :=
  Real.sqrt_pos.mpr (div_pos hq hp)

theorem expect_root (hp : ∀ i, 0 < p i) (q : ProbDist ι ℝ) :
    p.expect (root p q) = 1 - gap p q := by
  rw [gap, sub_sub_cancel, bhattacharyya, ProbDist.expect]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [root, Real.sqrt_div (q.nonneg _), Real.sqrt_mul (hp _).le, ← mul_div_assoc,
    div_eq_iff (Real.sqrt_pos.mpr (hp i)).ne', mul_right_comm, ← sq,
    Real.sq_sqrt (hp i).le]

theorem expect_deviation (hp : ∀ i, 0 < p i) (q : ProbDist ι ℝ) :
    p.expect (fun i => (root p q i - 1) ^ 2) = 2 * gap p q := by
  have he : p.expect (fun i => root p q i ^ 2) = 1 := by
    rw [ProbDist.expect, ← q.sum_eq_one]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [root, Real.sq_sqrt (div_nonneg (q.nonneg _) (hp _).le), mul_div_cancel₀ _ (hp i).ne']
  simp only [sub_sq, mul_one, one_pow, ProbDist.expect_add, ProbDist.expect_sub,
    ProbDist.expect_const_mul, ProbDist.expect_const, expect_root hp, he]
  ring

def control (t : ℝ) := 1 + (t - 1) ^ 2

def hedge (t : ℝ) := 2 - t + 2 * (t - 1) ^ 2

theorem control_pos (t : ℝ) : 0 < control t := by unfold control; positivity

theorem hedge_pos (t : ℝ) : 0 < hedge t := by
  unfold hedge
  nlinarith [sq_nonneg (4 * t - 5)]

theorem hedge_lower {t : ℝ} (ht : 1 / 2 ≤ t) : 1 ≤ t * hedge t := by
  unfold hedge
  nlinarith [mul_nonneg (sq_nonneg (t - 1)) (show 0 ≤ 2 * t - 1 by linarith)]

theorem expect_control (hp : ∀ i, 0 < p i) (q : ProbDist ι ℝ) :
    p.expect (fun i => control (root p q i)) = 1 + 2 * gap p q := by
  simp only [control, ProbDist.expect_add, ProbDist.expect_const, expect_deviation hp]

theorem expect_hedge (hp : ∀ i, 0 < p i) (q : ProbDist ι ℝ) :
    p.expect (fun i => hedge (root p q i)) = 1 + 5 * gap p q := by
  simp only [hedge, ProbDist.expect_add, ProbDist.expect_const_mul, ProbDist.expect_sub,
    ProbDist.expect_const, expect_deviation hp, expect_root hp]
  ring

end Rati.SLT.Hellinger
