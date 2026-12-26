/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.ControlMasks
public import Rati.Physics.ControlCompact
public import Mathlib.Order.BooleanSubalgebra

/-!
# Infinite controls with and without smallest factors

In both examples one tick suffices to wait or reset to any given state,
and all valid splits are compatible. On all subsets of the naturals each
bit gives a factor. On predicates decided from a finite prefix of an
infinite bit sequence, every nonzero factor can be split again.
-/

@[expose] public section

namespace Rati.Physics.Embedded.Masks

/-- Ordinary, independently writable bits are a full product. Requiring
arbitrary choices also at every Stone point is strictly stronger. -/
theorem infinite_bits :
    (plant (Set ℕ)).HasProduct ∧ ¬ (plant (Set ℕ)).FullSpectrum := by
  refine ⟨(hasProduct_iff_powerset _).mpr ⟨ℕ, ⟨OrderIso.refl _⟩⟩, fun full => ?_⟩
  let _ := full.finite
  let _ := Finite.of_injective _ (centerIso (Set ℕ)).symm.injective
  exact Set.infinite_univ (Set.finite_univ (α := Set ℕ))

abbrev Stream := ℕ → Bool

/-- Membership is decided by the first n bits for some finite n. -/
def cylinders : BooleanSubalgebra (Set Stream) where
  carrier := {U | ∃ n : ℕ, ∀ x y : Stream, (∀ i < n, x i = y i) → (x ∈ U ↔ y ∈ U)}
  supClosed' := by
    rintro U ⟨m, u⟩ V ⟨n, v⟩
    exact ⟨max m n, fun x y h => or_congr (u x y fun i hi => h i (lt_of_lt_of_le hi
      (le_max_left m n))) (v x y fun i hi => h i (lt_of_lt_of_le hi (le_max_right m n)))⟩
  infClosed' := by
    rintro U ⟨m, u⟩ V ⟨n, v⟩
    exact ⟨max m n, fun x y h => and_congr (u x y fun i hi => h i (lt_of_lt_of_le hi
      (le_max_left m n))) (v x y fun i hi => h i (lt_of_lt_of_le hi (le_max_right m n)))⟩
  bot_mem' := ⟨0, fun _ _ _ => Iff.rfl⟩
  compl_mem' := by
    rintro _ ⟨n, h⟩
    exact ⟨n, fun x y same => not_congr (h x y same)⟩

/-- Any nonempty prefix test can be split on one more bit. -/
theorem no_atom (U : cylinders) : ¬ IsAtom U := by
  intro atom
  obtain ⟨n, bound⟩ := U.property
  have nz : U.val ≠ ∅ := fun eq => atom.ne_bot (Subtype.ext eq)
  obtain ⟨x, hx⟩ := Set.nonempty_iff_ne_empty.mpr nz
  let V : cylinders := ⟨{y | y n = x n}, n + 1, fun a b same => by
    simp [same n (Nat.lt_succ_self n)]⟩
  have small : U ⊓ V ≠ ⊥ := by
    intro eq
    have h : x ∈ (U ⊓ V : cylinders).val := ⟨hx, rfl⟩
    rw [eq] at h
    exact h
  let y : Stream := fun i => if i = n then !(x i) else x i
  have same : ∀ i < n, x i = y i := fun i hi => by simp [y, hi.ne]
  have hy : y ∈ U.val := (bound x y same).mp hx
  rw [← (atom.le_iff_eq small).mp inf_le_left] at hy
  have bad : y n = x n := hy.2
  simp [y] at bad

theorem no_factors : IsEmpty (plant cylinders).Factor :=
  ⟨fun a => no_atom _ (((centerIso cylinders).isAtom_iff _).mpr a.property)⟩

/-- This plant admits common coordinates, but no system of independent
coordinates capable of accounting for every split. -/
theorem atomless_example :
    (plant cylinders).CommonCoordinates ∧ ¬ (plant cylinders).HasProduct := by
  refine ⟨common _, fun product => ?_⟩
  have inj := ((plant cylinders).hasProduct_iff_atomic.mp product).faithful
  have eq : (⊤ : cylinders) = ⊥ := inj (funext fun i => (no_factors.false i).elim)
  have mem : (fun _ => false) ∈ (⊤ : cylinders).val := trivial
  rw [eq] at mem
  exact mem

end Rati.Physics.Embedded.Masks
