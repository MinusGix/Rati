/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactProfile

/-!
# Combining tests on binary histories

Intersections over countably many traders still use just three
alternating quantifiers starting with a universal one. For finitely
many traders the complement has this form too.
-/

namespace Rati.LogicalInduction.Compact.Profile

open Finset

variable {S T : Set Bits} {A : ℕ → Set Bits} {m n i j : ℕ} {u v : Bits}

theorem Closed.inter (a : Closed S) (b : Closed T) : Closed (S ∩ T) := by
  intro u out
  by_cases yes : u ∈ S
  · obtain ⟨n, bad⟩ := b u fun h => out ⟨yes, h⟩
    exact ⟨n, fun v same ok => bad v same ok.2⟩
  obtain ⟨n, bad⟩ := a u yes
  exact ⟨n, fun v same ok => bad v same ok.1⟩

theorem Closed.union (a : Closed S) (b : Closed T) : Closed (S ∪ T) := by
  intro u out
  obtain ⟨n, l⟩ := a u fun h => out (.inl h)
  obtain ⟨m, r⟩ := b u fun h => out (.inr h)
  exact ⟨max n m, fun v same ok => ok.elim
    (l v (same.mono (le_max_left ..))) (r v (same.mono (le_max_right ..)))⟩

theorem FSigma.union (a : FSigma S) (b : FSigma T) : FSigma (S ∪ T) := by
  obtain ⟨U, l, e⟩ := a
  obtain ⟨V, r, f⟩ := b
  refine ⟨fun i => U i ∪ V i, fun i => (l i).union (r i), fun u => ?_⟩
  simp only [Set.mem_union, e, f, exists_or]

theorem FSigma.inter (a : FSigma S) (b : FSigma T) : FSigma (S ∩ T) := by
  obtain ⟨U, l, e⟩ := a
  obtain ⟨V, r, f⟩ := b
  refine ⟨fun n => U n.unpair.1 ∩ V n.unpair.2, fun _ => (l _).inter (r _), fun u => ?_⟩
  rw [Set.mem_inter_iff, e, f]
  constructor
  · rintro ⟨⟨i, yes⟩, ⟨j, ok⟩⟩
    exact ⟨Nat.pair i j, by simp only [Nat.unpair_pair]; exact ⟨yes, ok⟩⟩
  rintro ⟨n, left, right⟩
  exact ⟨⟨_, left⟩, ⟨_, right⟩⟩

theorem PiThree.inter (a : PiThree S) (b : PiThree T) : PiThree (S ∩ T) := by
  obtain ⟨U, l, e⟩ := a
  obtain ⟨V, r, f⟩ := b
  refine ⟨fun i => U i ∩ V i, fun i => (l i).inter (r i), fun u => ?_⟩
  simp only [Set.mem_inter_iff, e, f, forall_and]

theorem PiThree.union (a : PiThree S) (b : PiThree T) : PiThree (S ∪ T) := by
  obtain ⟨U, l, e⟩ := a
  obtain ⟨V, r, f⟩ := b
  refine ⟨fun n => U n.unpair.1 ∪ V n.unpair.2, fun _ => (l _).union (r _), fun u => ?_⟩
  rw [Set.mem_union, e, f]
  refine ⟨fun h _ => h.imp (fun u => u _) (fun v => v _), fun h => ?_⟩
  refine or_iff_not_imp_left.mpr fun miss j => ?_
  obtain ⟨i, out⟩ := not_forall.mp miss
  have yes := h (Nat.pair i j)
  simp only [Nat.unpair_pair] at yes
  exact Or.resolve_left yes out

theorem Single.both (h : Single S) : PiThree S ∧ PiThree Sᶜ := by
  obtain ⟨B, C, left, right, law⟩ := h
  have eq : S = B ∪ Cᶜ := Set.ext law
  rw [eq, Set.compl_union, compl_compl]
  exact ⟨left.piThree.union right.compl, left.compl.inter right.piThree⟩

theorem PiThree.all (h : ∀ i, PiThree (A i)) : PiThree {u | ∀ i, u ∈ A i} := by
  unfold PiThree at h
  choose B nice law using h
  refine ⟨fun n => B n.unpair.1 n.unpair.2, fun _ => nice _ _, fun u => ?_⟩
  constructor
  · exact fun all n => (law _ u).mp (all n.unpair.1) _
  exact fun hit i => (law _ u).mpr fun j => by simpa using hit (Nat.pair i j)

theorem PiThree.some_mem {ι : Type*} [Finite ι] {B : ι → Set Bits}
    (h : ∀ i, PiThree (B i)) : PiThree {u | ∃ i, u ∈ B i} := by
  classical
  have step (s : Finset ι) : PiThree {u | ∃ i ∈ s, u ∈ B i} := by
    induction s using Finset.induction_on with
    | empty =>
      apply FSigma.piThree
      apply Closed.fsigma
      exact fun _ _ => ⟨0, fun _ _ => by simp⟩
    | @insert a t _ ih =>
      have eq : {u | ∃ i ∈ insert a t, u ∈ B i} = B a ∪ {u | ∃ i ∈ t, u ∈ B i} := by
        ext
        simp
      rw [eq]
      exact (h a).union ih
  let := Fintype.ofFinite ι
  simpa using step univ

end Rati.LogicalInduction.Compact.Profile
