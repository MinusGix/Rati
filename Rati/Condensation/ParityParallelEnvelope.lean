/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelRegion

/-!
# The least joint budget for separate messages

Use the same singleton inverse as for the ordered tests, once on
each side independently. Either full bit makes the joint cost zero.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority TwoReader

variable (n : Noise) {l r j q : ℝ}

theorem side_positive (h : q ∈ Ioc (0 : ℝ) 1) : 0 < side n.p q := by
  rcases h.2.eq_or_lt with e|k
  · rw [e,side_one]
    exact binEntropy_pos n.pos (by linarith [n.small])
  have a := left_between n zero_le_one le_rfl h.1 k
  rw [left_zero,left_zero,left_zero,side_one,min_eq_left (by
    simpa [side] using binEntropy_nonneg n.pos.le (by linarith [n.small]))] at a
  simpa only [show side n.p 0 = 0 by simp [side]] using a

theorem side_nn (h : q ∈ Icc (0 : ℝ) 1) : 0 ≤ side n.p q := by
  rcases h.1.eq_or_lt with e|a
  · simp [← e,side]
  exact (side_positive n ⟨a,h.2⟩).le

/-- The first rate spends the second reader's budget. -/
def jointFloor (l r : ℝ) := joint n.p (firstMark n r) (firstMark n l)

theorem floor_attained (hl : 0 ≤ l) (hr : 0 ≤ r) :
    ∃ z ∈ attainable n, z.1 ≤ l ∧ z.2.1 ≤ r ∧ z.2.2 = jointFloor n l r := by
  have a := (first_greatest n hl).1
  have b := (first_greatest n hr).1
  exact ⟨_,attainable_marks n b.1 a.1,a.2,b.2,rfl⟩

theorem feasible_iff : feasible n (l,r,j) ↔ 0 ≤ l ∧ 0 ≤ r ∧ jointFloor n l r ≤ j := by
  constructor
  · intro h
    obtain ⟨q,hq,v,hv,le⟩ := (budget_iff n).mp h
    have hl : 0 ≤ l := (side_nn n hv).trans le.1
    have hr : 0 ≤ r := (side_nn n hq).trans le.2.1
    have a := first_greatest n hl
    have b := first_greatest n hr
    have aq : q ≤ firstMark n r := b.2 (show q ∈ _ from ⟨hq,le.2.1⟩)
    have av : v ≤ firstMark n l := a.2 (show v ∈ _ from ⟨hv,le.1⟩)
    exact ⟨hl,hr,(joint_anti n aq b.1.1.2 av a.1.1.2).trans le.2.2⟩
  rintro ⟨hl,hr,c⟩
  obtain ⟨z,h,a,b,e⟩ := floor_attained n hl hr
  exact ⟨z,h,a,b,e.trans_le c⟩

/-- On the curved part of the boundary all three costs are forced.
The boundary also includes silence when both allowances are zero. -/
theorem interior {z : ℝ × ℝ × ℝ} (ok : z ∈ attainable n)
    (hl : l < binEntropy n.p) (hr : r < binEntropy n.p)
    (le : z ≤ (l, r, jointFloor n l r)) : z = (l, r, jointFloor n l r) := by
  have h : feasible n (l, r, jointFloor n l r) := ⟨z,ok,le⟩
  obtain ⟨lo,ro,_⟩ := (feasible_iff n).mp h
  obtain ⟨q,hq,v,hv,k⟩ := (budget_iff n).mp (show feasible n z from ⟨z,ok,le_rfl⟩)
  have tq := first_greatest n ro
  have tv := first_greatest n lo
  have b : q ≤ firstMark n r := tq.2 (show q ∈ _ from ⟨hq,k.2.1.trans le.2.1⟩)
  have a : v ≤ firstMark n l := tv.2 (show v ∈ _ from ⟨hv,k.1.trans le.1⟩)
  have c : joint n.p q v ≤ joint n.p (firstMark n r) (firstMark n l) := k.2.2.trans le.2.2
  obtain ⟨x,ex⟩ := first_below n ro hr
  obtain ⟨y,ey⟩ := first_below n lo hl
  have qeq := b.eq_or_lt.resolve_right fun lt =>
    c.not_gt ((joint_anti n (le_refl _) x.2.le a y.2.le).trans_lt
      (joint_strict_left n (a.trans_lt y.2) hq.2 x.2.le lt))
  have veq := a.eq_or_lt.resolve_right fun lt =>
    c.not_gt ((joint_strict_right n x.2 hv.2 y.2.le lt).trans_le
      (joint_anti n b x.2.le le_rfl hv.2))
  rw [markCosts,qeq,veq,ex,ey] at k
  exact le.antisymm k

end Rati.Condensation.NoisyParity.Masks.Parallel
