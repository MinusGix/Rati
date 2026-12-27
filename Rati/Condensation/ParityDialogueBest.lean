/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialoguePin

/-!
# Classification of optimal first and second marks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

variable (n : Noise) {q r : ℝ}

/-- Dropping either mark would give a simultaneous solution at
a strictly smaller cost than the separate minimum. -/
theorem both_positive (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (le : Priority.cost n.p q r ≤ value n) : 0 < q ∧ 0 < r := by
  have neq : Priority.left n.p q r ≠ side n.p r := by
    intro e
    have h := Parallel.lower_marks n hq hr
    rw [Priority.cost,e] at le
    exact (beats_separate n).not_ge (h.trans le)
  exact ⟨hq.1.lt_of_ne (fun e => neq (by rw [← e,left_zero])),
    hr.1.lt_of_ne (fun e => neq (by simp [← e,Priority.left,side]))⟩

theorem partial_pin (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Ico (0 : ℝ) 1)
    (le : Priority.cost n.p q r ≤ value n) : Pin n q r := by
  obtain ⟨pos,u⟩ := both_positive n hq (Ico_subset_Icc_self hr) le
  rw [Priority.cost,max_le_iff,max_le_iff] at le
  obtain ⟨⟨a,b⟩,j⟩ := le
  have y : r ∈ Ioo (0 : ℝ) 1 := ⟨u,hr.2⟩
  have x : firstMark n (value n) ∈ Ioo (0 : ℝ) 1 :=
    ⟨first_pos n (positive n),(first_below n (positive n).le (below_bit n)).1.2⟩
  have e := (first_below n (positive n).le (below_bit n)).2
  have cap := (full_cap n).trans
    (full_le n (full_forces n (Ioo_subset_Icc_self x) (e.trans_le (full_cap n))))
  have k : q ≤ firstMark n (value n) :=
    (first_greatest n (positive n).le).2 (show q ∈ _ from ⟨hq,b⟩)
  have eq := k.eq_or_lt.resolve_right fun lt =>
    (lt_irrefl (value n)) (slack_joint n x y (below_bit n) cap e.le
      ((left_anti n k (Ico_subset_Icc_self hr)).trans a)
      ((joint_strict_left n hr.2 hq.2 x.2.le lt).trans_le j))
  subst q
  refine ⟨x,y,?_,?_,e.trans_le cap⟩
  · rw [e]
    exact a.eq_or_lt.resolve_right fun lt =>
      (lt_irrefl _) (slack_reply n x hr (below_bit n) b lt j)
  rw [e]
  exact j.eq_or_lt.resolve_right fun lt =>
    (lt_irrefl _) (slack_joint n x y (below_bit n) cap b a lt)

/-- The two alternatives can coexist. An interior optimum has
three tight budgets. A full reply has no residual dependence. -/
theorem best_iff (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    Priority.cost n.p q r = value n ↔
      (q = fullRate n ∧ r = 1 ∧ value n = fullPrice n) ∨ Pin n q r := by
  constructor
  · intro e
    rcases hr.2.eq_or_lt with k|k
    · subst r
      have h := full_necessary n hq (e.trans_le (full_cap n))
      exact .inl ⟨h,rfl,e.symm.trans (h.symm ▸ full_cost n)⟩
    exact .inr (partial_pin n hq ⟨hr.1,k⟩ e.le)
  rintro (⟨rfl,rfl,k⟩|h)
  · exact (full_cost n).trans k.symm
  exact h.cost.trans h.value_eq.symm

theorem first_forced (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (e : Priority.cost n.p q r = value n) : firstMark n (value n) = q := by
  rcases (best_iff n hq hr).mp e with ⟨u,_,v⟩|h
  · rw [v,u,full_first]
  exact h.first_eq

theorem pin_of_strict (h : value n < fullPrice n) : ∃ q r, Pin n q r := by
  obtain ⟨q,hq,r,hr,k⟩ := value_marks n
  exact ⟨q,r,((best_iff n hq hr).mp k).resolve_left fun x => h.ne x.2.2⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue
