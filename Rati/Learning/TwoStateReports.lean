/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateCells

/-!
# Binary guesses made from a randomized record

Each guess is a subset of the labels. Optimal sets can be chosen
nested as the prior increases. A mistake even at one underlying
observation gives a lower bound on the deficiency.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

variable {Y M : Type*} [Fintype Y] [Fintype M] (K : Channel Bool Y ℝ)
    (G : Channel Y M ℝ)

def share (S : Finset M) (y : Y) := ∑ m ∈ S, G y m

omit [Fintype Y] in
theorem share_mem (S : Finset M) (y : Y) : share G S y ∈ Icc 0 1 :=
  ⟨Finset.sum_nonneg fun m _ => (G y).nonneg m,
    (Finset.sum_le_univ_sum_of_nonneg (G y).nonneg).trans_eq (G y).sum_eq_one⟩

theorem line_comp (t : ℝ) (m : M) :
    line (G.comp K) t m = ∑ y, line K t y * G y m := by
  rw [line, comp_apply, comp_apply, Finset.sum_mul, Finset.sum_mul, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun y _ => ?_
  unfold line
  ring

theorem line_sum (t : ℝ) (S : Finset M) :
    ∑ m ∈ S, line (G.comp K) t m = ∑ y, line K t y * share G S y := by
  simp only [line_comp, share, Finset.mul_sum]
  exact Finset.sum_comm

theorem share_le (t : ℝ) (S : Finset M) :
    ∑ y, line K t y * share G S y ≤ curve (G.comp K) t := by
  rw [← line_sum]
  exact le_trans (Finset.sum_le_sum fun m _ => le_max_left _ (0 : ℝ))
    (Finset.sum_le_univ_sum_of_nonneg fun _ => le_max_right _ _)

def accept (t : ℝ) := Finset.univ.filter fun y => cut K y < t

theorem accept_mono : Monotone (accept K) := by
  intro t u h y hy
  exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, ((Finset.mem_filter.mp hy).2).trans_le h⟩

theorem accept_eq (t : ℝ) : ∑ y ∈ accept K t, line K t y = curve K t := by
  rw [accept, Finset.sum_filter]
  change _ = ∑ y, left K t y
  refine Finset.sum_congr rfl fun y _ => ?_
  split
  · next h =>
    rw [left, line_eq, max_eq_left (mul_nonneg (weight_nonneg K _) (sub_nonneg.mpr h.le))]
  · next h => exact (left_zero K (le_of_not_gt h)).symm

theorem gap_report (t : ℝ) : gap (G.comp K) K t =
    ∑ y, (left K t y - line K t y * share G (accept (G.comp K) t) y) := by
  rw [Finset.sum_sub_distrib, ← line_sum, accept_eq]
  rfl

theorem report_le [Nonempty Y] {t : ℝ} (ht : t ∈ Icc 0 1) (y : Y) :
    left K t y - line K t y * share G (accept (G.comp K) t) y ≤
      (G.comp K).deficiency K := by
  apply le_trans _ (gap_le_deficiency _ _ ht)
  rw [gap_report]
  apply Finset.single_le_sum _ (Finset.mem_univ y)
  intro z _
  rw [sub_nonneg]
  rcases le_total 0 (line K t z) with h | h
  · exact (mul_le_of_le_one_right h (share_mem G _ z).2).trans (le_max_left _ _)
  exact (mul_nonpos_of_nonpos_of_nonneg h (share_mem G _ z).1).trans (le_max_right _ _)

end Rati.Learning.Channel.TwoState.Storage
