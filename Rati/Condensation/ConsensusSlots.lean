/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.SparsePairs
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Finset.Max
import Mathlib.Data.Fintype.Powerset

/-!
# Reading out many reliable positions using only edge comparisons

If all but t slots agree, every comparison between agreeing slots
succeeds. A successful comparison must certify equality of the
requested values. The pattern alone then identifies t distinct
slots with the right values.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

variable {t : ℕ} {e : Edges t} {I : Type}

/-- A set cannot cut any of the selected edges. -/
def Closed (s : Edges t) (A : Finset (Slot t)) : Prop :=
  ∀ u ∈ s, u.1 ∈ A ↔ u.2 ∈ A

theorem Closed.union {A B : Finset (Slot t)} (a : Closed e A) (b : Closed e B) :
    Closed e (A ∪ B) := fun u h => by simp only [mem_union,a u h,b u h]

def Near (x : Slot t → I) (i : I) : Prop :=
  ∃ S : Finset (Slot t), S.card ≤ t ∧ ∀ j ∉ S, x j = i

variable {s : Edges t}

theorem cut_small (d : Hits e (2 * t)) {A S : Finset (Slot t)}
    (l : S.card ≤ t) (c : ∀ u ∈ e, u.1 ∉ S → u.2 ∉ S → u ∈ s)
    (a : Closed s A) (k : A.card ≤ 4 * t) : A.card < 3 * t := by
  by_contra! g
  have v : 3 * t ≤ Aᶜ.card := by rw [card_compl,Fintype.card_fin]; omega
  obtain ⟨u,h,b,w⟩ := d (A \ S) (Aᶜ \ S)
    (le_trans (by omega) (le_card_sdiff _ _)) (le_trans (by omega) (le_card_sdiff _ _))
  obtain ⟨x,y⟩ := mem_sdiff.mp b
  obtain ⟨z,j⟩ := mem_sdiff.mp w
  exact mem_compl.mp z ((a u (c u h y j)).mp x)

theorem largest (s : Edges t) :
    ∃ A : Finset (Slot t), Closed s A ∧ A.card ≤ 4 * t ∧
      ∀ B, Closed s B → B.card ≤ 4 * t → B.card ≤ A.card := by
  classical
  let T := univ.filter fun A : Finset (Slot t) => Closed s A ∧ A.card ≤ 4 * t
  have u : T.Nonempty :=
    ⟨∅,mem_filter.mpr ⟨mem_univ _,fun _ _ => by simp,by simp⟩⟩
  obtain ⟨A,a,b⟩ := exists_max_image T card u
  exact ⟨A,(mem_filter.mp a).2.1,(mem_filter.mp a).2.2,
    fun B e k => b B (mem_filter.mpr ⟨mem_univ _,e,k⟩)⟩

theorem elect (s : Edges t) :
    ∃ j : Fin t ↪ Slot t, ∀ {e}, Hits e (2 * t) → ∀ S : Finset (Slot t), S.card ≤ t →
      (∀ u ∈ e, u.1 ∉ S → u.2 ∉ S → u ∈ s) →
      ∀ B : Finset (Slot t), B.card ≤ t → Closed s B → ∀ i, j i ∉ B := by
  obtain ⟨A,a,l,y⟩ := largest s
  have h : Fintype.card (Fin t) ≤ Fintype.card ↥(Aᶜ : Finset (Slot t)) := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨j⟩ := Function.Embedding.nonempty_of_card_le h
  refine ⟨j.trans (Function.Embedding.subtype _),fun {e} d S p v B b c i m => ?_⟩
  have k := cut_small d p v a l
  have q := y (A ∪ B) (a.union c) ((card_union_le A B).trans (by omega))
  have w := eq_of_subset_of_card_le (subset_union_left (s₁ := A) (s₂ := B)) q
  have m' : (j i).val ∈ A ∪ B := mem_union_right A m
  rw [← w] at m'
  exact mem_compl.mp (j i).property m'

def pick (s : Edges t) := (elect s).choose

theorem pick_eq {D : Type} {x : Slot t → I} {i : I}
    (d : Hits e (2 * t)) (a : Near x i) (f : I → D)
    (c : ∀ u ∈ e, x u.1 = x u.2 → u ∈ s)
    (b : ∀ u ∈ s, f (x u.1) = f (x u.2)) (j : Fin t) :
    f (x (pick s j)) = f i := by
  classical
  obtain ⟨S,l,w⟩ := a
  let B := univ.filter fun v => f (x v) ≠ f i
  have m : B ⊆ S := fun y u => by
    by_contra h
    exact (mem_filter.mp u).2 (congrArg f (w y h))
  have q : Closed s B := by
    intro u h
    simp only [B,mem_filter,b u h,mem_univ]
  have h := (elect s).choose_spec d S l
    (fun u z p k => c u z ((w _ p).trans (w _ k).symm)) B ((card_le_card m).trans l) q j
  exact of_not_not fun y => h (mem_filter.mpr ⟨mem_univ _,y⟩)

end Rati.Condensation.Law.Marginal.Consensus
