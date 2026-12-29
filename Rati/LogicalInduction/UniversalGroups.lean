/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalRefreshLearn

/-!
# Finite groups of jointly active claims

The set S lists allowed supports. A world can assign arbitrary values
in [-1,1] within one allowed support and zero elsewhere. The largest
allowed support need not have finite size bounded uniformly across
worlds. A grouping partitions the language into finite pieces such
that every allowed support meets only a uniformly bounded number.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {P Q : Market ℕ R} {k m n i j : ℕ}
  {p q : ℕ → R} {A : Finset ℕ}

/-- Each coordinate is available in isolation. -/
def Full (S : Set (Finset ℕ)) : Prop := ∀ j, {j} ∈ S

/-- An allowed support or any of its subsets. -/
def Allowed (S : Set (Finset ℕ)) (F : Finset ℕ) : Prop := ∃ A ∈ S, F ⊆ A

/-- A static market with independent signs on each allowed support. -/
def stream (R : Type*) [Field R] [LinearOrder R] (S : Set (Finset ℕ)) :
    WorldStream (ℕ → R) :=
  .const {w | (∀ j, |w j| ≤ 1) ∧ ∃ F ∈ S, ∀ j ∉ F, w j = 0}

abbrev eval : (ℕ → R) → ℕ → R := id

/-- A single partition has finite classes and a uniform bound on how
many classes a world can touch. Empty classes are permitted. -/
def Grouped (S : Set (Finset ℕ)) : Prop :=
  ∃ block : ℕ → ℕ, (∀ b, ∃ m, ∀ j, block j = b → j < m) ∧
    ∃ K : ℕ, ∀ F ∈ S, (F.image block).card ≤ K

/-- A learner on constant targets. The number of coordinates needed
to fix a given day's entire output can depend on the target. -/
def Local (L : (ℕ → R) → Market ℕ R) : Prop :=
  ∀ p i, ∃ n, ∀ q, (∀ j < n, p j = q j) → L p i = L q i

/-- Successful reconstruction on the constant targets only. -/
def Learns (S : Set (Finset ℕ)) (L : (ℕ → R) → Market ℕ R) : Prop :=
  ∀ p, IsLogicalInductorStream (stream R S) eval Set.univ (fun _ => p) →
    IsLogicalInductorStream (stream R S) eval Set.univ (L p) ∧
      Approaches (stream R S) eval (fun _ => p) (L p)

theorem zero (h : Full S) (i : ℕ) : (0 : ℕ → R) ∈ (stream R S).atDay i :=
  ⟨by simp, {0}, h 0, fun _ _ => rfl⟩

theorem live (h : Full S) (i : ℕ) : ((stream R S).atDay i).Nonempty :=
  ⟨_, zero h i⟩

theorem single (h : Full S) (i j : ℕ) : Pi.single j (1 : R) ∈ (stream R S).atDay i := by
  refine ⟨fun k => ?_, {j}, h j, fun k hk => Pi.single_eq_of_ne ?_ _⟩
  · by_cases eq : k = j
    · simp [eq]
    simp [Pi.single_eq_of_ne eq]
  simpa using hk

theorem coefficient (h : Full S) {u : Portfolio ℕ R}
    (width : Spread ((stream R S).atDay i) eval u 1) (j : ℕ) : |u j| ≤ 1 := by
  have low := width _ (zero h i) _ (single h i j)
  have high := width _ (single h i j) _ (zero h i)
  simp only [eval, id_eq, value_single_left, mul_one, value_zero_left] at low high
  rw [abs_le]
  constructor <;> linarith

theorem coordinate (S : Set (Finset ℕ)) (i j : ℕ) :
    Spread ((stream R S).atDay i) eval (Finsupp.single j 1) 2 := by
  intro w hw v hv
  simp only [value_single, one_mul, eval, id_eq]
  linarith [(abs_le.mp (hw.1 j)).2, (abs_le.mp (hv.1 j)).1]

theorem identifies [Archimedean R] (h : Full S) :
    (Refresh.coordinates R).Identifies (stream R S) eval :=
  Refresh.identifies (live h) (fun j => ⟨0, 2, zero_le_two, coordinate S 0 j⟩)

end Rati.LogicalInduction.Universal.Groups
