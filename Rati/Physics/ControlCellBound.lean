/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlSensor
import Mathlib.Data.Fintype.EquivFin

/-!
# Finite obstructions to hiding sensor distinctions

A set of surroundings that cannot share a reading with k available
commands has a witness of size at most max 2 k. A violation of the
command budget itself needs at most k states. No bound on the number
of possible local register contents is needed.
-/

@[expose] public section

namespace Rati.Physics.Embedded.ClosedSystem

variable {I X Y S M A O : Type}

/-- To distinguish r functions, at most r-1 arguments suffice. -/
private theorem distinguish (f : I → X → Y) (inj : Function.Injective f) (L : Finset I) :
    ∃ U : Finset X, U.card ≤ L.card - 1 ∧
      ∀ i ∈ L, ∀ j ∈ L, (∀ x ∈ U, f i x = f j x) → i = j := by
  classical
  induction L using Finset.induction with
  | empty => exact ⟨∅, by simp⟩
  | @insert i L out ih =>
    obtain ⟨U, bound, sep⟩ := ih
    rw [Finset.card_insert_of_notMem out]
    have extend (W : Finset X) (sub : U ⊆ W) (size : W.card ≤ L.card)
        (new : ∀ j ∈ L, ¬ ∀ x ∈ W, f i x = f j x) :
        ∃ W : Finset X, W.card ≤ L.card + 1 - 1 ∧
          ∀ a ∈ insert i L, ∀ b ∈ insert i L, (∀ x ∈ W, f a x = f b x) → a = b := by
      refine ⟨W, by omega, fun a ha b hb agree => ?_⟩
      rcases Finset.mem_insert.mp ha with rfl | ha' <;>
        rcases Finset.mem_insert.mp hb with rfl | hb'
      · rfl
      · exact (new _ hb' agree).elim
      · exact (new _ ha' fun x hx => (agree x hx).symm).elim
      · exact sep _ ha' _ hb' (fun x hx => agree x (sub hx))
    by_cases same : ∃ j ∈ L, ∀ x ∈ U, f i x = f j x
    · obtain ⟨j, hj, matchU⟩ := same
      have diff : ∃ x, f i x ≠ f j x := by
        by_contra! all
        exact out (inj (funext all) ▸ hj)
      obtain ⟨x, ne⟩ := diff
      have pos := Finset.card_pos.mpr ⟨j, hj⟩
      apply extend (insert x U) (Finset.subset_insert ..) ((Finset.card_insert_le ..).trans
        (by omega))
      intro k hk eq
      have hit : j = k := sep _ hj _ hk fun y hy =>
        (matchU y hy).symm.trans (eq y (Finset.mem_insert_of_mem hy))
      subst k
      exact ne (eq x (Finset.mem_insert_self ..))
    · exact extend U Finset.Subset.rfl (by omega) fun j hj eq => same ⟨j, hj, eq⟩

private theorem too_many [Finite A] (bad : ¬ Nonempty (X ↪ A)) :
    Nonempty (Option A ↪ X) := by
  classical
  let _ := Fintype.ofFinite A
  rcases finite_or_infinite X with small | big
  · let _ := Fintype.ofFinite X
    rw [Function.Embedding.nonempty_iff_card_le, Fintype.card_option]
    exact lt_of_not_ge (mt Function.Embedding.nonempty_of_card_le bad)
  · exact ⟨(Fintype.equivFin (Option A)).toEmbedding.trans
      (Fin.valEmbedding.trans (Infinite.natEmbedding X))⟩

variable (F : ClosedSystem M S) (A : Type) [Fintype A] {D : Set S}

theorem command_obstruction (bad : ¬ ControlFactors.Width A (F.response D)) :
    ∃ U : Finset S, ↑U ⊆ D ∧ U.card ≤ Fintype.card A ∧
      ¬ ControlFactors.Width A (F.response ↑U) := by
  classical
  obtain ⟨e⟩ := too_many bad
  let f (i : Option A) := (e i).val
  have inj : Function.Injective f := fun _ _ eq => e.injective (Subtype.ext eq)
  obtain ⟨T, size, sep⟩ := distinguish f inj Finset.univ
  rw [Finset.card_univ, Fintype.card_option, Nat.add_sub_cancel] at size
  let U := T.image Subtype.val
  refine ⟨U, ?_, Finset.card_image_le.trans size, fun fits => ?_⟩
  · intro x hx
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp hx
    exact s.property
  · choose m hit using fun i => (e i).property
    apply fits.collision m
    intro i j eq
    apply sep i (Finset.mem_univ _) j (Finset.mem_univ _)
    intro x hx
    have localEq := congrFun eq ⟨x.val, Finset.mem_image_of_mem _ hx⟩
    exact (congrFun (hit i) x).symm.trans (localEq.trans (congrFun (hit j) x))

theorem cell_obstruction (bad : ¬ F.Cell A D) :
    ∃ U : Finset S, ↑U ⊆ D ∧ U.card ≤ max 2 (Fintype.card A) ∧ ¬ F.Cell A ↑U := by
  classical
  by_cases size : ControlFactors.Width A (F.response D)
  · have diff : ∃ s ∈ D, ∃ t ∈ D, F.signal s ≠ F.signal t := by
      by_contra! same
      exact bad ⟨same, size⟩
    obtain ⟨s, hs, t, ht, ne⟩ := diff
    have st : s ≠ t := fun eq => ne (eq ▸ rfl)
    exact ⟨{s, t}, by simpa using Set.pair_subset_iff.mpr (And.intro hs ht),
      by rw [Finset.card_pair st]; exact le_max_left _ _,
      fun h => ne (h.1 s (by simp) t (by simp))⟩
  · obtain ⟨U, sub, bound, fail⟩ := F.command_obstruction A size
    exact ⟨U, sub, bound.trans (le_max_right _ _), fun h => fail h.2⟩

/-- The proposed sensor colors the surroundings. No small forbidden
set of states may be monochromatic. -/
theorem admits_iff_small [Nonempty A] (sense : S → O) :
    F.Admits A sense ↔ ∀ U : Finset S, U.card ≤ max 2 (Fintype.card A) →
      ¬ F.Cell A ↑U → ∀ o, ¬ ∀ s ∈ U, sense s = o := by
  rw [admits_iff]
  constructor
  · intro ok U _ bad o mono
    exact bad ((ok o).restrict fun s hs => mono s hs)
  · intro ok o
    by_contra fail
    obtain ⟨U, sub, size, bad⟩ := F.cell_obstruction A fail
    exact ok U size bad o (fun _ hs => sub hs)

end Rati.Physics.Embedded.ClosedSystem
