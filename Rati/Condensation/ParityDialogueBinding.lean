/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialoguePhase

/-!
# Tight budgets including complete replies
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority TwoReader

/-- A budget at which every affordable pair of marks exhausts both
singleton allowances. Unless the reply is complete the joint allowance
must be spent too. This covers both the frontier and a minimax tie
where one solution leaves the joint allowance unused. -/
structure Binding (n : Noise) (t : ℝ × ℝ × ℝ) : Prop where
  cheap : t.2.1 < binEntropy n.p
  spent : ∀ {q r : ℝ}, q ∈ Icc (0 : ℝ) 1 → r ∈ Icc (0 : ℝ) 1 → prices n q r ≤ t →
    Priority.left n.p q r = t.1 ∧ side n.p q = t.2.1 ∧ (r < 1 → joint n.p q r = t.2.2)

variable (n : Noise) {q r u v : ℝ} {t : ℝ × ℝ × ℝ}

theorem minimum_binding : Binding n (value n,value n,value n) := by
  refine ⟨below_bit n,fun {q r} a b e => ?_⟩
  have k : Priority.cost n.p q r = value n :=
    (maxExcess_le.mpr e).antisymm (lower_marks n a b)
  obtain ⟨s,l⟩ := tight n a b k
  exact ⟨l,s,fun h => (partial_pin n a ⟨b.1,h⟩ k.le).residual.trans s⟩

/-- Every pair on the frontier is forced by its own prices. This
includes a full reply and either rate zero. -/
theorem frontier_forces (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1)
    (h : side n.p q < binEntropy n.p)
    (k : Priority.left n.p q r < Priority.left n.p q 1 ∨ r = 1)
    (i : u ∈ Icc (0 : ℝ) 1) (j : v ∈ Icc (0 : ℝ) 1)
    (c : prices n u v ≤ prices n q r) : u = q ∧ v = r := by
  have l := Parallel.side_nn n a
  have m := reply_nonneg n a.2 b
  obtain ⟨x,y⟩ := corner_le n m l i j c.2.1 c.1
  rw [first_unique n a h] at x y
  have lt : q < 1 := a.2.lt_of_ne fun e => h.ne (by rw [e,side_one])
  rcases k with k|rfl
  · rw [fill_unique n a.2 k b rfl] at y
    exact joint_forces n lt (b.2.lt_of_ne fun e => k.ne (by rw [e])) x y c.2.2
  have w : joint n.p u v ≤ joint n.p q 1 := c.2.2
  rw [joint_swap n.p q,joint_one] at w
  have e := j.2.eq_or_lt.resolve_right fun t => w.not_gt (joint_pos n (x.trans_lt lt) t)
  subst v
  exact ⟨x.eq_or_lt.resolve_right fun k => c.1.not_gt (full_strict n k),rfl⟩

theorem frontier_binding (a : q ∈ Icc (0 : ℝ) 1) (b : r ∈ Icc (0 : ℝ) 1)
    (h : side n.p q < binEntropy n.p)
    (k : Priority.left n.p q r < Priority.left n.p q 1 ∨ r = 1) :
    Binding n (prices n q r) := by
  refine ⟨h,fun {u v} i j c => ?_⟩
  obtain ⟨rfl,rfl⟩ := frontier_forces n a b h k i j c
  exact ⟨rfl,rfl,fun _ => rfl⟩

theorem Binding.cap {n : Noise} (h : Binding n t) (a : q ∈ Icc (0 : ℝ) 1)
    (b : side n.p q ≤ t.2.1) (j : 0 ≤ t.2.2) : t.1 ≤ Priority.left n.p q 1 := by
  refine le_of_not_gt fun lt => lt.ne (h.spent a (right_mem_Icc.mpr zero_le_one)
    ⟨lt.le,b,?_⟩).1
  change joint n.p q 1 ≤ _
  rwa [joint_swap,joint_one]

end Rati.Condensation.NoisyParity.Masks.Dialogue
