/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueCosts

/-!
# One reply reduces to two ordered marks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local Parallel TwoReader

variable {I J A B : Type} [Fintype I] [Fintype J]
  (n : Noise) (x : Axis I) (y : Axis J) (f : I → A) (g : A → J → B)

/-- Costs of a first mark followed by a mark on the same bit value
only after the first answer was silent. -/
def prices (q r : ℝ) : ℝ × ℝ × ℝ := (Priority.left n.p q r,side n.p q,joint n.p q r)

omit [Fintype I] [Fintype J] in
theorem focused (a : A) (b : B) :
    Function.FactorsThrough (flags (miss f a) (miss (g a) b)) (talk f g) := by
  intro w z h
  obtain ⟨e,k⟩ := Prod.mk.inj h
  by_cases u : f z.1 = a
  · rw [e,u] at k
    simp [flags,Local.reply,miss,hit,e,u,k]
  simp [flags,Local.reply,miss,hit,e,u]

/-- The first message and one branch of the reply give a lower bound
even if all other branches carry information as well. -/
theorem focus_cost (a : A) (b : B)
    (l : width x (miss f a) ≤ 1) (r : width y (miss (g a) b) ≤ 1) :
    Priority.left n.p (width x (miss f a)) (width y (miss (g a) b)) ≤
      (tableCosts n x y (talk f g)).1 := by
  have c := follow_floor n (rate_mem _ _ _).1 (rate_mem _ _ _).1 l
    (rate_mem _ _ _).1 (rate_mem _ _ _).1 r
  rw [← Local.given_left] at c
  refine c.trans (sub_le_sub ((Axis.table n x y).H_mono ?_) le_rfl)
  exact fun _ _ h => Prod.ext (focused f g a b (congrArg Prod.fst h))
    (congrArg (@Prod.snd (A × B) I) h)

variable [Finite A] [Finite B]

theorem focus_joint (a : A) (b : B)
    (l : width x (miss f a) ≤ 1) (r : width y (miss (g a) b) ≤ 1) :
    joint n.p (width x (miss f a)) (width y (miss (g a) b)) ≤
      (tableCosts n x y (talk f g)).2.2 := by
  refine (rect_minimum n (rate_mem _ _ _).1 (rate_mem _ _ _).1 l
    (rate_mem _ _ _).1 (rate_mem _ _ _).1 r).trans ?_
  unfold miss
  simp only [rate_compl,sub_sub_cancel]
  apply term_bound n x y f (g a) (talk f g) (a,b) (a,b)
  intro w
  by_cases e : f w.1 = a <;> simp [talk,send,e]

/-- Arbitrary finite messages with one reply are dominated in all
three coordinates by two ordered marks. The widths record which
probabilities may need to be supplied by new masks. -/
theorem reduce_widths :
    ∃ q, Width x q ∧ ∃ r, Width y r ∧ prices n q r ≤ tableCosts n x y (talk f g) := by
  have j : 0 ≤ (tableCosts n x y (talk f g)).2.2 := Cells.joint_nonneg _ n x y
  rcases le_total (charge n x y f) (binEntropy n.p) with h|h
  swap
  · refine ⟨1,Width.one x,0,Width.zero y,?_⟩
    rw [prices,side_one,joint_one,show Priority.left n.p 1 0 = 0 by simp [Priority.left]]
    exact ⟨first_nonneg n x y f g,h.trans_eq (second_cost n x y f g).symm,j⟩
  obtain ⟨a,pop⟩ := popular n x y h
  have l : width x (miss f a) ≤ 1 := by rw [miss_mass]; linarith only [pop]
  have c := (miss_charge n x y f a l).trans_eq (second_cost n x y f g).symm
  refine ⟨_,⟨l,_,rfl⟩,?_⟩
  by_cases k : ∃ b, 1/2 ≤ y.marginal.mass (g a) b
  · obtain ⟨b,q⟩ := k
    have r : width y (miss (g a) b) ≤ 1 := by rw [miss_mass]; linarith only [q]
    exact ⟨_,⟨r,_,rfl⟩,focus_cost n x y f g a b l r,c,focus_joint n x y f g a b l r⟩
  push Not at k
  refine ⟨1,Width.one y,?_⟩
  rw [prices,joint_swap,joint_one]
  exact ⟨full_after n x y f g a (fun b => (k b).le),c,j⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue
