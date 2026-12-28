/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.ConsensusSlots

/-!
# Majority on the visible alphabet

If the vote differs from the value of a nearly constant input,
at least 3t slots have changed away from the common value.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

variable {I J : Type} {t : ℕ}

def Wins (x : Slot t → I) (i : I) : Prop :=
  ∃ S : Finset (Slot t), S.card < 4 * t ∧ ∀ v ∉ S, x v = i

theorem Near.wins (l : 0 < t) {x : Slot t → I} {i} (a : Near x i) : Wins x i := by
  obtain ⟨S,b,h⟩ := a
  exact ⟨S,by omega,h⟩

theorem Wins.unique {x : Slot t → I} {i j : I} (a : Wins x i) (b : Wins x j) : i = j := by
  obtain ⟨S,c,f⟩ := a
  obtain ⟨T,d,g⟩ := b
  obtain ⟨v,_,h⟩ := exists_mem_notMem_of_card_lt_card (s := S ∪ T) (t := univ)
    (by rw [card_univ,Fintype.card_fin]; have := card_union_le S T; omega)
  exact (f v (fun u => h (mem_union_left _ u))).symm.trans (g v (fun u => h (mem_union_right _ u)))

open scoped Classical in
def vote (d : J) (y : Slot t → J) : J :=
  if l : ∃ j, Wins y j then l.choose else d

theorem Wins.vote_eq (d : J) {y : Slot t → J} {j : J} (a : Wins y j) : vote d y = j := by
  have l : ∃ i, Wins y i := ⟨j,a⟩
  rw [vote,dite_eq_left l]
  exact l.choose_spec.unique a

theorem change_set_of {x : Slot t → I} {i : I} {S : Finset (Slot t)}
    (a : ∀ v ∉ S, x v = i) (d : J)
    (f : J → I) (b : Injective f) (y : Slot t → J) (m : i ≠ f (vote d y)) :
    ∃ A : Finset (Slot t), 4 * t - S.card ≤ A.card ∧ ∀ v ∈ A, x v = i ∧ x v ≠ f (y v) := by
  classical
  let B := univ.filter fun v => i ≠ f (y v)
  have c : 4 * t ≤ B.card := by
    by_contra! g
    obtain ⟨v,_,w⟩ := exists_mem_notMem_of_card_lt_card (s := B) (t := univ)
      (by rw [card_univ,Fintype.card_fin]; omega)
    have u (v) (e : v ∉ B) : i = f (y v) :=
      of_not_not fun l => e (mem_filter.mpr ⟨mem_univ _,l⟩)
    have l : Wins y (y v) := ⟨B,g,fun j k => b ((u j k).symm.trans (u v w))⟩
    exact m ((u v w).trans (congrArg f (l.vote_eq d).symm))
  refine ⟨B \ S,(Nat.sub_le_sub_right c _).trans (le_card_sdiff _ _),fun v h => ?_⟩
  obtain ⟨l,p⟩ := mem_sdiff.mp h
  exact ⟨a v p,by rw [a v p]; exact (mem_filter.mp l).2⟩

theorem change_set {x : Slot t → I} {i : I} (a : Near x i) (d : J)
    (f : J → I) (b : Injective f) (y : Slot t → J) (m : i ≠ f (vote d y)) :
    ∃ A : Finset (Slot t), 3 * t ≤ A.card ∧ ∀ v ∈ A, x v = i ∧ x v ≠ f (y v) := by
  obtain ⟨S,e,w⟩ := a
  obtain ⟨A,c,h⟩ := change_set_of w d f b y m
  exact ⟨A,by omega,h⟩

end Rati.Condensation.Law.Marginal.Consensus
