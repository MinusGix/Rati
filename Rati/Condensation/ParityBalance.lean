/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBudget

/-!
# Pinning the best priority score by information balance

The two reports contain I nats about each other. Give the message exactly
I nats of mutual information with each report. With the singleton costs
equalized this is one scalar equation. Whenever its solution is at or
below the AND budget, it uniquely determines the best two mark biases.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

variable (n : Noise) {t u x y : ℝ}

/-- The equation equates three pairwise mutual informations. -/
def Pinned (t : ℝ) : Prop :=
  t ∈ budgets n ∧ balancedInfo n t = log 2 - binEntropy n.p

theorem pinned_iff (ht : t ∈ budgets n) : Pinned n t ↔ remaining n t = t := by
  rw [Pinned, and_iff_right ht, remaining_eq n ht]
  constructor <;> intro eq <;> linarith

theorem pin_exists (high : log 2 - binEntropy n.p ≤ balancedInfo n (binEntropy n.p / 2)) :
    ∃! t, Pinned n t := by
  have pos := sub_pos.mpr (binEntropy_lt_log_two.mpr (show n.p ≠ 2⁻¹ by linarith [n.small]))
  obtain ⟨t,ht,eq⟩ := intermediate_value_Icc (budget_pos n).le (info_continuous n)
    (show log 2 - binEntropy n.p ∈ Icc (balancedInfo n 0)
      (balancedInfo n (binEntropy n.p / 2)) from ⟨(info_zero n).trans_le pos.le,high⟩)
  exact ⟨t,⟨ht,eq⟩,fun _ h => (info_strict n).injOn h.1 ht (h.2.trans eq.symm)⟩

namespace Pinned

variable {n} (root : Pinned n t)
include root

theorem pos : 0 < t := by
  have h := sub_pos.mpr (binEntropy_lt_log_two.mpr (show n.p ≠ 2⁻¹ by linarith [n.small]))
  exact ((info_strict n).lt_iff_lt (start_mem n) root.1).mp
    ((info_zero n).trans_lt (h.trans_eq root.2.symm))

/-- The information residual bounds the score error without any derivative estimates. -/
theorem error (hu : u ∈ budgets n) :
    |u - t| ≤ |balancedInfo n u - (log 2 - binEntropy n.p)| := by
  rw [← root.2]
  rcases le_total t u with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h)]
    exact le_trans (h.eq_or_lt.elim (fun e => by rw [e, sub_self, sub_self])
      (fun lt => (info_growth n root.1 hu lt).le)) (le_abs_self _)
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h), abs_sub_comm (balancedInfo n u)]
    exact le_trans (h.eq_or_lt.elim (fun e => by rw [e, sub_self, sub_self])
      (fun lt => (info_growth n hu root.1 lt).le)) (le_abs_self _)

theorem costs :
    left n.p (firstMark n t) (secondMark n t) = t ∧ side n.p (firstMark n t) = t ∧
      joint n.p (firstMark n t) (secondMark n t) = t :=
  ⟨(second_spec n root.1).2,(first_spec n root.1).2,(pinned_iff n root.1).mp root⟩

theorem value : cost n.p (firstMark n t) (secondMark n t) = t := by
  rw [cost, root.costs.1,root.costs.2.1,root.costs.2.2,max_self,max_self]

/-- The two balanced biases are the unique minimizing pair, including
among degenerate, one-sided and very large marks. -/
theorem optimal (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    cost n.p x y ≤ t ↔ x = firstMark n t ∧ y = secondMark n t := by
  constructor
  · intro h
    rw [cost, max_le_iff, max_le_iff] at h
    obtain ⟨l,r⟩ := marks_le n root.1 hx hy h.1.2 h.1.1
    have a := (first_spec n root.1).1.2
    have b := (second_spec n root.1).1.2
    have eq := root.costs.2.2
    have lo := (joint_strict_right n a).antitoneOn hy.2 b.le r
    have hi := (joint_strict_left n (r.trans_lt b)).antitoneOn hx.2 a.le l
    exact ⟨l.eq_or_lt.resolve_right (fun lt =>
        (h.2.trans_eq eq.symm).not_gt (lo.trans_lt (joint_strict_left n (r.trans_lt b)
          hx.2 a.le lt))),
      r.eq_or_lt.resolve_right (fun lt =>
        (h.2.trans_eq eq.symm).not_gt ((joint_strict_right n a hy.2 b.le lt).trans_le hi))⟩
  · rintro ⟨rfl,rfl⟩
    exact root.value.le

theorem lower (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) : t ≤ cost n.p x y := by
  by_contra! cheap
  obtain ⟨rfl,rfl⟩ := (root.optimal hx hy).mp cheap.le
  exact cheap.ne root.value

/-- A trial pair brackets the optimum by the smallest and largest of
its three costs. This works even for approximate, unbalanced marks. -/
theorem sandwich (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1) :
    min (min (left n.p x y) (side n.p x)) (joint n.p x y) ≤ t ∧ t ≤ cost n.p x y := by
  refine ⟨?_,root.lower hx hy⟩
  by_contra! h
  rw [lt_min_iff,lt_min_iff] at h
  rcases hx.2.eq_or_lt with eq | lt
  · exact h.2.not_ge ((eq ▸ joint_one n.p y : joint n.p x y = 0).trans_le root.pos.le)
  have q := (first_spec n root.1).1.2
  have r := (second_spec n root.1).1.2
  have a : firstMark n t ≤ x :=
    (fill_le_iff n root.1 zero_lt_one hx).mpr (by rw [left_zero]; exact h.1.2.le)
  have b : secondMark n t ≤ y := (fill_le_iff n root.1 q hy).mpr
    (h.1.1.le.trans (left_anti n a hy))
  exact h.2.not_ge (((joint_strict_right n lt).antitoneOn r.le hy.2 b).trans
    (((joint_strict_left n r).antitoneOn q.le hx.2 a).trans_eq root.costs.2.2))

/-- Two diagonal corners suffice to enclose both exact marks.
The joint term is unnecessary once a score enclosure is available. -/
theorem enclose {a b c d : ℝ} (ha : a ∈ Icc (0 : ℝ) 1) (hb : b ∈ Icc (0 : ℝ) 1)
    (hc : c ∈ Icc (0 : ℝ) 1) (hd : d ∈ Icc (0 : ℝ) 1)
    (loB : side n.p a ≤ t) (loA : left n.p a c ≤ t)
    (hiB : t ≤ side n.p b) (hiA : t ≤ left n.p b d) :
    firstMark n t ∈ Icc a b ∧ secondMark n t ∈ Icc c d := by
  obtain ⟨l,k⟩ := marks_le n root.1 ha hc loB loA
  have q : firstMark n t ≤ b :=
    (fill_le_iff n root.1 zero_lt_one hb).mpr (by rwa [left_zero])
  exact ⟨⟨l,q⟩,k,(fill_le_iff n root.1 (first_spec n root.1).1.2 hd).mpr
    (hiA.trans (left_anti n q hd))⟩

/-- Neither of the two marks is vacuous. The second one has to be larger
because the first announcement preempts it. -/
theorem biases : 0 < firstMark n t ∧ firstMark n t < secondMark n t ∧ secondMark n t < 1 := by
  have q := (first_spec n root.1).1
  have r := (second_spec n root.1).1
  have pos := (first_zero n).symm.trans_lt (first_strict n (start_mem n) root.1 root.pos)
  have le : firstMark n t ≤ secondMark n t := by
    have k := (left_anti n pos.le (Ico_subset_Icc_self q))
    rw [left_zero,root.costs.2.1] at k
    exact (marks_le n root.1 (Ico_subset_Icc_self q) (Ico_subset_Icc_self q)
      root.costs.2.1.le k).2
  have small : (1-n.p) * firstMark n t < 1 := by nlinarith [n.pos,q.2]
  have h := mul_pos pos (binEntropy_pos (mul_pos (by linarith [n.small]) pos) small)
  refine ⟨pos,le.lt_of_ne ?_,r.2⟩
  intro eq
  have z := root.costs
  rw [← eq] at z
  unfold left side at z
  linarith only [h,z.1,z.2.1]

end Pinned

end Rati.Condensation.NoisyParity.Masks.Priority
