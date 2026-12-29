/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPairChain
import Mathlib.Data.Rat.Encodable

/-!
# Splitting prices on flexible coordinates

A finite set of coordinates is flexible in a set of rows if a
single row can avoid any given finite set of forbidden entries on
these coordinates. Assign either half of a price code arbitrarily
on all of them, while respecting every coupling between entries.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace PairCode

variable {K J : Type*}

variable {Φ : Type*}

abbrev Cell (Φ : Type*) := Φ × ℚ

def Flexible (A : Set (Φ → ℚ)) (F : Finset Φ) :=
  ∀ S : Finset (Cell Φ), ∃ p ∈ A, ∀ j ∈ F, (j, p j) ∉ S

def Realizes (f : Cell Φ → Label) (A : Set (Φ → ℚ)) :=
  ∀ F, Flexible A F → ∀ b (want : Φ → ℕ), ∃ p ∈ A, ∀ j ∈ F, f (j, p j) b = want j

variable [Countable Φ] [Countable J]

theorem codes (A : J → Set (Φ → ℚ)) :
    ∃ f : Cell Φ → Label, Function.Injective f ∧ ∀ t, Realizes f (A t) := by
  classical
  let Task := Bool × J × (Σ F : Finset Φ, F → ℕ)
  let ticket : Task → Request (Cell Φ) := fun ⟨b, t, F, want⟩ => {
    side := b
    want := fun x => if h : x.1 ∈ F then want ⟨x.1, h⟩ else 0
    options := (fun p : Φ → ℚ => F.image fun j => (j, p j)) '' A t }
  obtain ⟨f, inj, work⟩ := exists_pair ticket
  refine ⟨f, inj, fun t F free b want => ?_⟩
  let job : Task := (b, t, ⟨F, fun j => want j.val⟩)
  have good : (ticket job).Fresh := by
    intro S
    obtain ⟨p, fit, fresh⟩ := free S
    refine ⟨_, ⟨p, fit, rfl⟩, ?_⟩
    rintro _ mem
    obtain ⟨j, hj, rfl⟩ := mem_image.mp mem
    exact fresh j hj
  obtain ⟨_, ⟨p, fit, rfl⟩, eq⟩ := work job good
  refine ⟨p, fit, fun j hj => ?_⟩
  simpa only [job, ticket, dite_eq_left hj] using
    eq (j, p j) (mem_image_of_mem (fun i => (i, p i)) hj)

end PairCode

end Rati.LogicalInduction.Compact
