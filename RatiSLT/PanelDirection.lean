/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PanelTilt
import Rati.Math.TriangularProduct

/-! # A score for estimating one mixing weight

Vote for the first endpoint in proportion to its excess expected
count. The expected score varies linearly along the segment and its
slope controls the second moment budget throughout the segment.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math Experiments Panels Triangular Set Real

variable {I W : Type*} [Fintype I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {p : ∀ i, W → ProbDist (Y i) ℝ} {N : I → ℕ} {x y : W}
    [TopologicalSpace W] {M : Mixtures W} {u v w : ℝ}

def panelVote (N : I → ℕ) (p : ∀ i, W → ProbDist (Y i) ℝ) (x y : W)
    (j : Σ i, Y i) := vote (counts N p x j) (counts N p y j)

omit [Fintype I] [TopologicalSpace W] in
theorem panelVote_mem (j : Σ i, Y i) :
    panelVote N p x y j ∈ Icc (-1 : ℝ) 1 :=
  vote_mem (counts_nonneg _ _ _ _) (counts_nonneg _ _ _ _)

omit [Fintype I] in
theorem counts_mix (h : AffineLaws M p) (hu : u ∈ Icc (0 : ℝ) 1)
    (j : Σ i, Y i) :
    counts N p (M.mix x y u) j =
      (1 - u) * counts N p x j + u * counts N p y j := by
  simp only [counts, h _ _ x y u hu]
  ring

theorem panelVote_shift (h : AffineLaws M p) (hu : u ∈ Icc (0 : ℝ) 1)
    (hv : v ∈ Icc (0 : ℝ) 1) :
    linear (panelVote N p x y) (counts N p (M.mix x y u)) -
      linear (panelVote N p x y) (counts N p (M.mix x y v)) =
      -(u - v) * separation N p x y := by
  rw [linear, linear, ← Finset.sum_sub_distrib, separation, distance, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [counts_mix h hu, counts_mix h hv]
  have he : (counts N p x j - counts N p y j) * panelVote N p x y j =
      term (counts N p x j) (counts N p y j) := by
    rw [panelVote, vote, term, ← mul_div_assoc, sq]
  rw [← he]
  ring

theorem panelVote_second (h : AffineLaws M p) (hu : u ∈ Icc (0 : ℝ) 1) :
    quadratic (panelVote N p x y) (counts N p (M.mix x y u)) ≤ separation N p x y := by
  refine Finset.sum_le_sum fun j _ => ?_
  have ha := counts_nonneg N p x j
  have hb := counts_nonneg N p y j
  rw [counts_mix h hu, vote_square ha hb]
  exact mul_le_mul_of_nonneg_right (add_le_add
    (mul_le_of_le_one_left ha (sub_le_self _ hu.1))
    (mul_le_of_le_one_left hb hu.2)) (sq_nonneg _)

end Rati.SLT.LawFamily
