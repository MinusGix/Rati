/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AccumulatedExperiments
import Rati.Learning.TriangularLaw
import Rati.Math.TriangularScale

/-! # Statistical distance in independent panels

Each panel i has its own experiment and number of independent
replicas. Flatten the expected outcome counts into a single vector.
Triangular discrimination of these vectors is additive over panels.
At distance at most one the joint laws retain substantial overlap.
-/

noncomputable section
namespace Rati.Learning.Experiments.Panels
open Rati.Math Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W} {g : W → ℝ}

abbrev Data (N : I → ℕ) (Y : I → Type*) := (i : I) → Fin (N i) → Y i

def counts (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x : W) (j : Σ i, Y i) :=
  (N j.1 : ℝ) * p j.1 x j.2

def separation (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :=
  distance (counts N p x) (counts N p y)

omit [Fintype I] in
theorem counts_nonneg (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x : W) (j) :
    0 ≤ counts N p x j := mul_nonneg (Nat.cast_nonneg _) ((p _ _).nonneg _)

theorem separation_sum (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :
    separation N p x y = ∑ i, (N i : ℝ) *
      ∑ a, term (p i x a) (p i y a) := by
  simp only [separation, distance, counts, Fintype.sum_sigma, term_scale, Finset.mul_sum]

theorem separation_nonneg (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :
    0 ≤ separation N p x y :=
  distance_nonneg (counts_nonneg _ _ _) (counts_nonneg _ _ _)

theorem separation_self (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x : W) :
    separation N p x x = 0 := distance_self _

theorem separation_comm (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :
    separation N p x y = separation N p y x := distance_comm _ _

theorem affinity_term {A : Type*} [Fintype A] (u v : ProbDist A ℝ) :
    2 * (1 - bhattacharyya u v) ≤ ∑ a, term (u a) (v a) := by
  have h := Finset.sum_le_sum (s := Finset.univ) fun a _ =>
    hellinger_le_term (u.nonneg a) (v.nonneg a)
  rw [Finset.sum_sub_distrib, Finset.sum_add_distrib, u.sum_eq_one, v.sum_eq_one,
    ← Finset.mul_sum] at h
  unfold bhattacharyya
  linarith only [h]

variable [DecidableEq I]

def joint (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x : W) : ProbDist (Data N Y) ℝ :=
  ProbDist.pi fun i => (p i x).iid (N i)

theorem joint_discrimination (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :
    (joint N p x).triangular (joint N p y) ≤ separation N p x y := by
  rw [separation_sum]
  exact (ProbDist.triangular_pi (fun i => (p i x).iid (N i)) (fun i => (p i y).iid (N i))).trans
    (Finset.sum_le_sum fun i _ => ProbDist.triangular_iid _ _ _)

theorem affinity_gap (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W) :
    2 * (1 - bhattacharyya (joint N p x) (joint N p y)) ≤ separation N p x y :=
  (affinity_term _ _).trans (joint_discrimination N p x y)

theorem overlap (h : separation N p x y ≤ 1) :
    1 / 4 ≤ 1 - tvDist (joint N p x) (joint N p y) := by
  refine le_trans ?_ (ProbDist.triangular_overlap _ _)
  linarith only [(joint_discrimination _ _ _ _).trans h]

theorem two_values (h : separation N p x y ≤ 1) (a b : ℝ) (z : Data N Y → ℝ) :
    (a-b)^2 / 4 ≤
      (joint N p x).expect (fun w => (z w - a)^2) +
      (joint N p y).expect (fun w => (z w - b)^2) := by
  refine le_trans ?_ (ProbDist.triangular_variance _ _ _ _ _)
  have ht := (joint_discrimination _ _ _ _).trans h
  linarith only [mul_le_mul_of_nonneg_right ht (sq_nonneg (a-b))]

end Rati.Learning.Experiments.Panels
