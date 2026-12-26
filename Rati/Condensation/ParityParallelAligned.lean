/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelReduction

/-!
# Exact costs for two tests of a common bit

The only message that can leave any dependence is silence. This
remains true at mark probability zero or one.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Local

variable {I J : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J) (u : I → Bool) (v : J → Bool)

omit [Fintype I] in
private theorem hit_true : hit u true = u := by
  funext i
  cases h : u i <;> simp [hit,h]

omit [Fintype I] in
private theorem hit_false : hit u false = fun i => !u i := by
  funext i
  cases h : u i <;> simp [hit,h]

/-- If a mark identifies the bit, every rectangle on that arm has
zero conditional mutual information. -/
theorem pure_row (p a b c d : ℝ) (h : a = 0 ∨ b = 0) : rect p a b c d = 0 := by
  rw [rect_swap]
  rcases h with rfl|rfl <;> simp [rect,pairEntropy]

theorem one_bit (l : rate x u false = 0 ∨ rate x u true = 0)
    (r : rate y v false = 0 ∨ rate y v true = 0) :
    (tableCosts n x y (send u v)).2.2 =
      rect n.p (1-rate x u false) (1-rate x u true)
        (1-rate y v false) (1-rate y v true) := by
  rw [joint_sum,Finset.sum_eq_single (false,false)]
  · simp only [term,hit_false,rate_compl]
  · rintro ⟨i,j⟩ _ ne
    cases i <;> cases j
    · exact (ne rfl).elim
    · rw [term,rect_swap]
      simp only [hit_true]
      exact pure_row _ _ _ _ _ r
    all_goals
      simp only [term,hit_true]
      exact pure_row _ _ _ _ _ l
  · simp

/-- Matching the marked bits attains all three bounds at once. -/
theorem aligned {q r : ℝ}
    (h : Aligned q r (rate x u false) (rate x u true) (rate y v false) (rate y v true)) :
    tableCosts n x y (send u v) = markCosts n q r := by
  have l : rate x u false = 0 ∨ rate x u true = 0 := h.imp (·.1) (·.1)
  have k : rate y v false = 0 ∨ rate y v true = 0 := h.imp (·.2.2.1) (·.2.2.1)
  have first := first_cost n x y u v
  have second := second_cost n x y u v
  rw [charge_flag] at first second
  have last := one_bit n x y u v l k
  have swap (a : ℝ) : single n.p a 0 = side n.p a := by
    rw [← single_pure,single,single,add_comm]
  apply Prod.ext
  · rcases h with ⟨_,_,m,t⟩|⟨_,_,m,t⟩ <;> simpa [m,t,swap,single_pure,markCosts] using first
  refine Prod.ext ?_ ?_
  · rcases h with ⟨m,t,_⟩|⟨m,t,_⟩ <;> simpa [m,t,swap,single_pure,markCosts] using second
  change (tableCosts n x y (send u v)).2.2 = joint n.p q r
  rw [last]
  rcases h with ⟨a,b,c,d⟩ | ⟨a,b,c,d⟩
  · rw [a,b,c,d,sub_zero,rect_joint]
  rw [a,b,c,d,sub_zero,rect_flip,rect_swap,rect_flip,sub_sub_cancel,rect_joint,joint_swap]

end Rati.Condensation.NoisyParity.Masks.Parallel
