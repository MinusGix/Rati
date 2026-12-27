/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueEnvelope

/-!
# Exactly when one reply improves the joint budget
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local TwoReader

variable (n : Noise) {l r x y : ℝ}

theorem first_pos (h : 0 < l) : 0 < firstMark n l := by
  rcases le_or_gt (binEntropy n.p) l with high|low
  · rw [first_full n high]
    exact zero_lt_one
  obtain ⟨a,e⟩ := first_below n h.le low
  exact a.1.lt_of_ne fun k => h.ne' (by rw [← e,← k]; simp [side])

theorem discount (hx : 0 < x) (hy : y ∈ Ioc (0 : ℝ) 1) :
    Priority.left n.p x y < side n.p y := by
  have c : 0 < 1-n.p := by linarith only [n.small]
  have b := binEntropy_pos (mul_pos c hy.1)
    ((mul_le_of_le_one_right c.le hy.2).trans_lt (by linarith only [n.pos]))
  unfold Priority.left side
  linarith only [mul_pos hx b]

theorem reply_larger (hx : x ∈ Ioc (0 : ℝ) 1) (hl : l ∈ Ioo 0 (binEntropy n.p)) :
    firstMark n l < fill n l x := by
  obtain ⟨a,e⟩ := first_below n hl.1.le hl.2
  have b := (discount n hx.1 ⟨first_pos n hl.1,a.2.le⟩).trans_eq e
  rcases le_or_gt (Priority.left n.p x 1) l with hi|lo
  · rw [fill_one n hi]
    exact a.2
  have h := fill_greatest n hl.1.le x
  refine (h.2 (show firstMark n l ∈ _ from ⟨Ico_subset_Icc_self a,b.le⟩)).lt_of_ne fun eq => ?_
  exact b.ne (eq.symm ▸ (fill_below n hx.2 hl.1.le lo).2)

theorem gain (hl : l ∈ Ioo 0 (binEntropy n.p)) (hr : r ∈ Ioo 0 (binEntropy n.p)) :
    jointFloor n l r < Parallel.jointFloor n l r := by
  have a := (first_below n hr.1.le hr.2).1
  exact joint_strict_right n a.2 (first_greatest n hl.1.le).1.1.2
    (fill_greatest n hl.1.le _).1.1.2 (reply_larger n ⟨first_pos n hr.1,a.2.le⟩ hl)

/-- Adaptivity improves the least joint cost throughout the open
square of positive singleton budgets below the bit price. On all
other nonnegative budgets the two floors coincide. -/
theorem gain_iff (hl : 0 ≤ l) (hr : 0 ≤ r) :
    jointFloor n l r < Parallel.jointFloor n l r ↔
      l ∈ Ioo 0 (binEntropy n.p) ∧ r ∈ Ioo 0 (binEntropy n.p) := by
  refine ⟨fun k => ?_,fun h => gain n h.1 h.2⟩
  unfold jointFloor Parallel.jointFloor at k
  rcases hr.eq_or_lt with e|p
  · rw [← e,first_zero] at k
    exact (lt_irrefl _ k).elim
  rcases lt_or_ge r (binEntropy n.p) with small|high
  swap
  · rw [first_full n high,joint_one,joint_one] at k
    exact (lt_irrefl _ k).elim
  have a := (first_below n hr small).1
  refine ⟨⟨hl.lt_of_ne ?_,lt_of_not_ge ?_⟩,p,small⟩
  · intro e
    have pos : 0 < Priority.left n.p (firstMark n r) 1 := by
      rw [bit_reply]
      exact mul_pos (by linarith only [a.2]) (binEntropy_pos n.pos (by linarith only [n.small]))
    have z := fill_unique n a.2.le pos (left_mem_Icc.mpr zero_le_one) (by simp [Priority.left])
    rw [← e,first_zero,z] at k
    exact lt_irrefl _ k
  intro h
  have b : Priority.left n.p (firstMark n r) 1 ≤ l :=
    (left_anti n a.1 (right_mem_Icc.mpr zero_le_one)).trans
      (by rwa [left_zero,side_one])
  rw [first_full n h,fill_one n b] at k
  exact lt_irrefl _ k

end Rati.Condensation.NoisyParity.Masks.Dialogue
