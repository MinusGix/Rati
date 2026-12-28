/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.MeanTail

/-!
# Simultaneous accuracy of all empirical frequencies
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Set

variable {E : Type*} [Fintype E] (p : ProbDist E ℝ) (N : ℕ) [NeZero N]

/-- A distribution-free bound on the probability of a sup norm error
of at least `r`. -/
theorem empirical_tail {r : ℝ} (hr : r ∈ Ioc (0 : ℝ) 1) :
    (p.iid N).chance (fun w => r ≤ dist (empirical w).prob p.prob) ≤
      Fintype.card E * (2 * Real.exp (-N * r^2 / 4)) := by
  classical
  let P := fun e (w : Fin N → E) => r ≤ |empirical w e - p e|
  calc
    _ ≤ (p.iid N).chance (fun w => ∃ e, P e w) := by
      apply chance_mono
      intro w hw
      by_contra! h
      refine (not_lt.mpr hw) ((dist_pi_lt_iff hr.1).mpr fun e => ?_)
      rw [Real.dist_eq]
      exact lt_of_not_ge (h e)
    _ ≤ ∑ e, (p.iid N).chance (P e) := (p.iid N).chance_union P
    _ ≤ ∑ _ : E, 2 * Real.exp (-N * r^2 / 4) := by
      apply Finset.sum_le_sum
      intro e _
      simpa [P,expect] using p.mean_tail N (f := fun x => if x = e then 1 else 0)
        (fun x => by split <;> norm_num) ⟨hr.1.le,hr.2⟩
    _ = _ := by simp

end Rati.Learning.ProbDist
