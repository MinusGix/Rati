/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.VanishingPairs
public import Rati.Condensation.SlotMajority

/-!
# A single large component certifies a comparison pattern

With at most half a block of exceptions, all surviving edges
outside the exceptions force a component with more than five
eighths of the vertices. Its positions can be chosen from the
pattern alone.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function

open Consensus
variable {t r : ℕ} {s e : Edges t} {K : Type}

def Reliable (K : Type) (s : Edges t) :=
  ∃ j : Fin t ↪ Slot t, ∀ y : Slot t → K, (∀ u ∈ s, y u.1 = y u.2) →
    ∃ k, Tolerates (3 * t) y k ∧ ∀ m, y (j m) = k

private theorem small_cut (d : Hits e (2 * t)) {S : Finset (Slot t)} (c : S.card ≤ r)
    (l : ∀ u ∈ e, u.1 ∉ S → u.2 ∉ S → u ∈ s) {A : Finset (Slot t)} (a : Closed s A)
    (k : 2 * t + r ≤ Aᶜ.card) : A.card < 2 * t + r := by
  by_contra! h
  obtain ⟨u,b,f,w⟩ := d (A \ S) (Aᶜ \ S)
    (le_trans (by omega) (le_card_sdiff _ _)) (le_trans (by omega) (le_card_sdiff _ _))
  obtain ⟨x,y⟩ := mem_sdiff.mp f
  obtain ⟨z,j⟩ := mem_sdiff.mp w
  exact mem_compl.mp z ((a u (l u b y j)).mp x)

theorem reliable (p : 0 < t) (z : 2 * r ≤ t) (d : Hits e (2 * t)) {S : Finset (Slot t)}
    (c : S.card ≤ r) (l : ∀ u ∈ e, u.1 ∉ S → u.2 ∉ S → u ∈ s) : Reliable K s := by
  classical
  obtain ⟨A,a,g,v⟩ := largest s
  have m {B : Finset (Slot t)} (w : Closed s B) (b : B.card ≤ 4 * t) : B.card < 2 * t+r :=
    small_cut d c l w (by rw [card_compl,Fintype.card_fin]; omega)
  have f := m a g
  have h {B : Finset (Slot t)} (w : Closed s B) (b : B.card ≤ 4 * t) : B ⊆ A := by
    have u := card_union_le A B
    have i := m w b
    have e' := small_cut d c l (a.union w) (by rw [card_compl,Fintype.card_fin]; omega)
    have q := eq_of_subset_of_card_le (subset_union_left (s₁ := A) (s₂ := B))
      (v _ (a.union w) (by omega))
    exact fun _ b => q.symm ▸ mem_union_right A b
  have b : Fintype.card (Fin t) ≤ Fintype.card ↥(Aᶜ : Finset (Slot t)) := by
    rw [Fintype.card_coe,card_compl,Fintype.card_fin,Fintype.card_fin]
    omega
  obtain ⟨j⟩ := Embedding.nonempty_of_card_le b
  refine ⟨j.trans (Embedding.subtype _),fun y w => ?_⟩
  let i := j ⟨0,p⟩
  let B := univ.filter fun v => y v = y i.val
  have u : Closed s B := fun v b => by simp only [B,mem_filter,mem_univ,w v b]
  have q : 4 * t < B.card := lt_of_not_ge fun z =>
    mem_compl.mp i.property (h u z (mem_filter.mpr ⟨mem_univ _,rfl⟩))
  have o : Bᶜ ⊆ A := h (fun v m => by simp only [mem_compl,u v m])
    (by rw [card_compl,Fintype.card_fin]; omega)
  have good (k) (n : k ∉ A) : y k = y i.val := (mem_filter.mp
    (show k ∈ B from Classical.byContradiction fun x => n (o (mem_compl.mpr x)))).2
  exact ⟨_,⟨A,by omega,good⟩,fun k => good _ (mem_compl.mp (j k).property)⟩

theorem wide_wins {y : Slot t → K} {k : K} (p : 0 < t)
    (h : Tolerates (3 * t) y k) : Wins y k := by
  obtain ⟨S,l,u⟩ := h
  exact ⟨S,by omega,u⟩

end Rati.Condensation.Law.Marginal.Arithmetic
