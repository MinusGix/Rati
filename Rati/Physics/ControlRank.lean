/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.ControlPreparedProduct
public import Mathlib.Data.Set.Card
import Mathlib.Data.Fintype.Powerset

/-!
# Local guarantees with residual uncertainty

From an unknown state, executing a word leaves a set of possible states.
On a finite system, the inclusion-minimal attainable sets are exactly the
images of minimum rank words. They also coincide with the reachable images
on which no future word can identify two distinct states. This gives an
intrinsic finite description of every achievable guarantee, with or without
a reset word.
-/

@[expose] public section

namespace Rati.Physics.EditAction

variable {X A : Type} (E : EditAction X A)

/-- The remaining uncertainty after a word. -/
def image (w : List A) := Set.range (E.execute w)

theorem image_append (u v : List A) : E.image (u ++ v) = E.execute v '' E.image u := by
  rw [image, image, ← Set.range_comp]
  exact congrArg Set.range (funext (E.execute_append u v))

theorem image_subset (u v : List A) : E.image (u ++ v) ⊆ E.image v := by
  rintro _ ⟨x, rfl⟩
  exact ⟨E.execute u x, (E.execute_append u v x).symm⟩

theorem can_iff_image (D : Set X) : E.Can D ↔ ∃ w, E.image w ⊆ D := by
  unfold Can image
  simp only [Set.range_subset_iff]

/-- Strongest attainable postconditions. -/
def MinimalImage (D : Set X) : Prop := E.Can D ∧ ∀ B ⊆ D, E.Can B → D ⊆ B

/-- No finite word can leave fewer possibilities. -/
def Minimum (u : List A) : Prop := ∀ v, (E.image u).encard ≤ (E.image v).encard

variable [Finite X] {u v : List A}

theorem exists_minimum : ∃ u, E.Minimum u := by
  classical
  have someRank : ∃ n, ∃ w, (E.image w).ncard = n := ⟨_, [], rfl⟩
  obtain ⟨u, eq⟩ := Nat.find_spec someRank
  refine ⟨u, fun v => ?_⟩
  rw [← (E.image u).toFinite.cast_ncard_eq, ← (E.image v).toFinite.cast_ncard_eq]
  exact Nat.cast_le.mpr (eq.le.trans (Nat.find_min' someRank ⟨v, rfl⟩))

omit [Finite X] in
theorem minimum_append (h : E.Minimum u) (v : List A) : E.Minimum (u ++ v) := by
  intro w
  rw [image_append]
  exact (Set.encard_image_le ..).trans (h w)

theorem minimal_iff_minimum (D : Set X) :
    E.MinimalImage D ↔ ∃ w, E.Minimum w ∧ E.image w = D := by
  constructor
  · rintro ⟨can, small⟩
    obtain ⟨v, sub⟩ := (E.can_iff_image _).mp can
    obtain ⟨u, h⟩ := E.exists_minimum
    have incl := (E.image_subset u v).trans sub
    exact ⟨_, E.minimum_append h v, Set.Subset.antisymm incl
      (small _ incl ((E.can_iff_image _).mpr ⟨_, Set.Subset.rfl⟩))⟩
  · rintro ⟨w, h, rfl⟩
    refine ⟨(E.can_iff_image _).mpr ⟨_, Set.Subset.rfl⟩, fun D sub ok => ?_⟩
    obtain ⟨v, hv⟩ := (E.can_iff_image _).mp ok
    exact (D.toFinite.eq_of_subset_of_encard_le sub ((h v).trans (Set.encard_mono hv))).ge

theorem minimum_iff_injective (u : List A) :
    E.Minimum u ↔ ∀ v, Set.InjOn (E.execute v) (E.image u) := by
  constructor
  · intro h v
    apply (E.image u).toFinite.injOn_of_encard_image_eq
    apply le_antisymm (Set.encard_image_le ..)
    rw [← image_append]
    exact h _
  · intro h v
    have smaller := Set.encard_mono (E.image_subset u v)
    rwa [image_append, (h v).encard_image] at smaller

/-- All minimal images have the same residual distinctions in the sense
that applying any minimum word sends each one bijectively to its own image. -/
theorem minimum_bijective (hu : E.Minimum u) (hv : E.Minimum v) :
    Set.BijOn (E.execute v) (E.image u) (E.image v) := by
  refine ⟨fun x _ => ⟨x, rfl⟩, (E.minimum_iff_injective _).mp hu v, ?_⟩
  have eq := (E.image v).toFinite.eq_of_subset_of_encard_le' (E.image_subset u v) (hv (u ++ v))
  rw [image_append] at eq
  exact eq.ge

theorem can_iff_minimal (D : Set X) :
    E.Can D ↔ ∃ B ⊆ D, E.MinimalImage B := by
  rw [can_iff_image]
  constructor
  · rintro ⟨v, sub⟩
    obtain ⟨u, h⟩ := E.exists_minimum
    exact ⟨_, (E.image_subset u v).trans sub, (E.minimal_iff_minimum _).mpr
      ⟨_, E.minimum_append h v, rfl⟩⟩
  · rintro ⟨B, sub, h⟩
    obtain ⟨w, hw⟩ := (E.can_iff_image _).mp h.1
    exact ⟨w, hw.trans sub⟩

/-- Pairwise synchronization within the invariant contexts suffices for
one common reset. No prior register factorization is needed. -/
theorem setting_iff_pairs :
    Nonempty E.Setting ↔ ∀ x y, E.env x = E.env y → ∃ u, E.execute u x = E.execute u y := by
  constructor
  · rintro ⟨r⟩ x y same
    obtain ⟨w, ok⟩ := r.possible
    exact ⟨w, by rw [ok, ok, same]⟩
  · intro test
    obtain ⟨w, best⟩ := E.exists_minimum
    have reset : E.Reset w := by
      intro x y same
      obtain ⟨v, eq⟩ := test (E.execute w x) (E.execute w y) (by simpa using same)
      exact (E.minimum_iff_injective w).mp best v ⟨x, rfl⟩ ⟨y, rfl⟩ eq
    obtain ⟨r, _⟩ := (E.reset_iff w).mp reset
    exact ⟨r⟩

theorem minimum_iff_reset [Nonempty E.Setting] (u : List A) : E.Minimum u ↔ E.Reset u := by
  constructor
  · intro h x y same
    obtain ⟨v, eq⟩ := E.setting_iff_pairs.mp ‹_› (E.execute u x) (E.execute u y) (by simpa)
    exact (E.minimum_iff_injective _).mp h v ⟨x, rfl⟩ ⟨y, rfl⟩ eq
  · intro h
    rw [minimum_iff_injective]
    rintro v _ ⟨x, rfl⟩ _ ⟨y, rfl⟩ eq
    exact h _ _ (by simpa using congrArg E.env eq)

/-- The exact uniform control menu can be read directly from the
strongest guarantees and the autonomous dynamics. -/
theorem intervention_iff (step : X → X) (f : ℕ → E.Context → E.Context) :
    f ∈ E.interventions step ↔ ∃ D, E.MinimalImage D ∧
      ∀ x ∈ D, ∀ n, E.observe step x n = f n (E.env x) := by
  rw [mem_interventions, can_iff_minimal]
  exact ⟨fun ⟨D, sub, ok⟩ => ⟨D, ok, fun _ hx => sub hx⟩,
    fun ⟨D, ok, all⟩ => ⟨D, fun x => all x, ok⟩⟩

omit [Finite X] in
/-- Track reached subsets, which usually repeat before the full
transformation does. The bound is strict and includes the empty word. -/
theorem can_iff_bounded [Fintype X] (D : Set X) :
    E.Can D ↔ ∃ w : List A, w.length < 2 ^ Fintype.card X ∧ E.image w ⊆ D := by
  classical
  rw [can_iff_image]
  refine ⟨?_, fun ⟨w, _, sub⟩ => ⟨w, sub⟩⟩
  rintro ⟨u, ok⟩
  have stable : EditFactors.Stable E.image := by
    intro v w eq t
    rw [image_append, image_append, eq]
  obtain ⟨w, short, eq⟩ := stable.short_word u
  exact ⟨w, by simpa using short, by rwa [eq]⟩

end Rati.Physics.EditAction
