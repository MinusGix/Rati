/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueMinimum

/-!
# Strict improvement when a budget is slack
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local TwoReader

variable (n : Noise) {q r t : ℝ}

/-- Strict slack survives a small decrease in a positive probability. -/
private theorem smaller {f : ℝ → ℝ} (c : Continuous f) (pos : 0 < q) (lt : f q < t) :
    ∃ x ∈ Ioo 0 q, f x < t := by
  obtain ⟨a,b,⟨p,k⟩,s⟩ :=
    (c.continuousAt.eventually_lt continuousAt_const lt).exists_Ioo_subset
  obtain ⟨x,h,l⟩ := exists_between (max_lt p pos)
  exact ⟨x,⟨(max_lt_iff.mp h).2,l⟩,s ⟨(max_lt_iff.mp h).1,l.trans k⟩⟩

private theorem larger {f : ℝ → ℝ} (c : Continuous f) (low : r < 1) (lt : f r < t) :
    ∃ y ∈ Ioo r 1, f y < t := by
  obtain ⟨a,b,⟨p,k⟩,s⟩ :=
    (c.continuousAt.eventually_lt continuousAt_const lt).exists_Ioo_subset
  obtain ⟨y,h,l⟩ := exists_between (lt_min k low)
  exact ⟨y,⟨h,(lt_min_iff.mp l).2⟩,s ⟨p.trans h,(lt_min_iff.mp l).1⟩⟩

/-- Use spare reply capacity to lower the joint term, then shrink
the first mark. Both adjustments may be arbitrarily small. -/
theorem slack_reply (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1)
    (ht : t < binEntropy n.p) (a : side n.p q ≤ t)
    (b : Priority.left n.p q r < t) (j : joint n.p q r ≤ t) :
    value n < t := by
  obtain ⟨y,hy,u⟩ := larger (f := Priority.left n.p q) (by unfold Priority.left; fun_prop) hr.2 b
  have k := (joint_strict_right n hq.2 hr.2.le hy.2.le hy.1).trans_le j
  let f := fun x => max (Priority.left n.p x y) (joint n.p x y)
  have c : Continuous f := by
    unfold f joint Priority.left side entropy second
    fun_prop
  obtain ⟨x,hx,w⟩ := smaller c hq.1 (show f q < t from max_lt u k)
  have rise := left_rise n zero_le_one hx.1.le hq.2.le hx.2 (.inr (by
    rw [left_zero,left_zero,side_one]
    exact a.trans_lt ht))
  rw [left_zero,left_zero] at rise
  refine (lower_marks n ⟨hx.1.le,hx.2.le.trans hq.2.le⟩
    ⟨hr.1.trans hy.1.le,hy.2.le⟩).trans_lt ?_
  exact max_lt (max_lt (max_lt_iff.mp w).1 (rise.trans_le a)) (max_lt_iff.mp w).2

/-- When the full reply is at least as expensive as the budget,
a partial reply cannot be optimal with a slack joint cost. -/
theorem slack_joint (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (ht : t < binEntropy n.p) (full : t ≤ Priority.left n.p q 1)
    (a : side n.p q ≤ t) (b : Priority.left n.p q r ≤ t) (j : joint n.p q r < t) :
    value n < t := by
  have c : Continuous (joint n.p q) := by
    unfold joint Priority.left entropy second
    fun_prop
  obtain ⟨y,hy,k⟩ := smaller c hr.1 j
  have p := (left_between n hq.2.le hy.1.le hy.2 hr.2).trans_le b
  exact slack_reply n hq ⟨hy.1.le,hy.2.trans hr.2⟩ ht a
    ((min_lt_iff.mp p).resolve_right full.not_gt) k.le

end Rati.Condensation.NoisyParity.Masks.Dialogue
