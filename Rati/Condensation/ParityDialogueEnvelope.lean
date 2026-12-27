/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueRegion
import Rati.Condensation.ParityParallelEnvelope

/-!
# The joint floor for two successive messages
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local TwoReader

variable (n : Noise) {l r j : ℝ}

/-- The first sender spends the second reader's allowance. The reply
then takes advantage of the occasions when the first sender spoke. -/
def jointFloor (l r : ℝ) := joint n.p (firstMark n r) (fill n l (firstMark n r))

theorem floor_attained (hl : 0 ≤ l) (hr : 0 ≤ r) :
    ∃ z ∈ attainable n, z.1 ≤ l ∧ z.2.1 ≤ r ∧ z.2.2 = jointFloor n l r := by
  have a := (first_greatest n hr).1
  have b := (fill_greatest n hl (firstMark n r)).1
  exact ⟨_,attainable_marks n a.1 b.1,b.2,a.2,rfl⟩

theorem feasible_iff : feasible n (l,r,j) ↔ 0 ≤ l ∧ 0 ≤ r ∧ jointFloor n l r ≤ j := by
  constructor
  · intro h
    obtain ⟨q,hq,v,hv,le⟩ := (budget_iff n).mp h
    have hl : 0 ≤ l := (reply_nonneg n hq.2 hv).trans le.1
    have hr : 0 ≤ r := (Parallel.side_nn n hq).trans le.2.1
    obtain ⟨a,b⟩ := corner_le n hl hr hq hv le.2.1 le.1
    exact ⟨hl,hr,(joint_anti n a (first_greatest n hr).1.1.2 b
      (fill_greatest n hl _).1.1.2).trans le.2.2⟩
  rintro ⟨hl,hr,c⟩
  obtain ⟨z,h,a,b,e⟩ := floor_attained n hl hr
  exact ⟨z,h,a,b,e.trans_le c⟩

/-- Equal allowances give the same scalar test as in the pinning
argument. Here it applies to any nonnegative allowance. -/
theorem diagonal {t : ℝ} : feasible n (t,t,t) ↔ 0 ≤ t ∧ remaining n t ≤ t := by
  rw [feasible_iff]
  simp only [jointFloor,remaining,secondMark,and_self_left]

/-- A zero residual is possible if and only if a whole bit is
affordable, possibly only as a reply. -/
theorem zero_iff (hl : 0 ≤ l) (hr : 0 ≤ r) :
    feasible n (l,r,0) ↔ binEntropy n.p ≤ r ∨ Priority.left n.p (firstMark n r) 1 ≤ l := by
  rw [feasible_iff,and_iff_right hl,and_iff_right hr,jointFloor]
  constructor
  · intro h
    by_contra! low
    have x := (first_below n hr low.1).1.2
    have y := (fill_below n x.le hl low.2).1.2
    exact (joint_pos n x y).not_ge h
  rintro (h|h)
  · rw [first_full n h,joint_one]
  rw [fill_one n h,joint_swap,joint_one]

theorem interior {z : ℝ × ℝ × ℝ} (ok : z ∈ attainable n)
    (hl : l < Priority.left n.p (firstMark n r) 1) (hr : r < binEntropy n.p)
    (le : z ≤ (l, r, jointFloor n l r)) : z = (l, r, jointFloor n l r) := by
  obtain ⟨lo,ro,_⟩ := (feasible_iff n).mp ⟨z,ok,le⟩
  obtain ⟨q,hq,v,hv,k⟩ := (budget_iff n).mp (show feasible n z from ⟨z,ok,le_rfl⟩)
  obtain ⟨a,b⟩ := corner_le n lo ro hq hv (k.2.1.trans le.2.1) (k.1.trans le.1)
  obtain ⟨x,ex⟩ := first_below n ro hr
  obtain ⟨y,ey⟩ := fill_below n x.2.le lo hl
  obtain ⟨u,w⟩ := joint_forces n x.2 y.2 a b (k.2.2.trans le.2.2)
  rw [prices,u,w,ex,ey] at k
  exact le.antisymm k

end Rati.Condensation.NoisyParity.Masks.Dialogue
