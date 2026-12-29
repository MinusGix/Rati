/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupTrial

/-!
# From pathwise safety to a uniform budget on allowed supports

A learner on all safe constant prices must work on every sequence of
dyadically weighted supports. Obtain a cylinder with a common variation
budget. Vary just the next support, keeping all other stages fixed,
and subtract the output-independent baseline. This subtraction preserves
every price change and leaves a single indicator to be learned.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset
open Coding

/-- A common variation bound on all allowed supports, with a single
amplitude and a common cutoff for the coordinates to be predicted. -/
theorem uniform_of_codes {S : Set (Finset ℕ)} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
    {W : WorldStream (ℕ → R)} {D : (ℕ → R) → Market ℕ R} (someSupport : S.Nonempty)
    (live : ∀ i, (W.atDay i).Nonempty)
    (width : ∀ i j, Spread (W.atDay i) eval (Finsupp.single j 1) 2)
    (localD : Local D)
    (learn : ∀ x : Code S, IsLogicalInductorStream W eval Set.univ (D (price R x)) ∧
      Approaches W eval (fun _ => price R x) (D (price R x))) :
    ∃ (L : Finset ℕ → Market ℕ R) (k m : ℕ) (δ B : R), 0 < δ ∧
      (∀ F i, ∃ n, ∀ G, (∀ j < n, j ∈ F ↔ j ∈ G) → L F i = L G i) ∧
      (∀ F, Allowed S F → ∃ N, ∀ i ≥ N, ∀ j ≥ k,
        |L F i j - (if j ∈ F then δ else 0)| ≤ δ / 4) ∧
      ∀ F, Allowed S F → ∀ n ≥ m, ∀ f : ℕ → ℕ,
        ∑ i ∈ Ico m n, |L F (i + 1) (f i) - L F i (f i)| ≤ B := by
  obtain ⟨a, pass⟩ := Trial.exists_of_codes someSupport live width localD learn
  exact ⟨a.run D, a.steps, a.start, _, a.cap, mass_pos R a.steps, a.depends localD,
    fun F hF => (pass F hF).1, fun F hF => (pass F hF).2⟩

theorem uniform_of_learns {S : Set (Finset ℕ)} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
    {D : (ℕ → R) → Market ℕ R} (full : Full S) (localD : Local D) (learn : Learns S D) :
    ∃ (L : Finset ℕ → Market ℕ R) (k m : ℕ) (δ B : R), 0 < δ ∧
      (∀ F i, ∃ n, ∀ G, (∀ j < n, j ∈ F ↔ j ∈ G) → L F i = L G i) ∧
      (∀ F, Allowed S F → ∃ N, ∀ i ≥ N, ∀ j ≥ k,
        |L F i j - (if j ∈ F then δ else 0)| ≤ δ / 4) ∧
      ∀ F, Allowed S F → ∀ n ≥ m, ∀ f : ℕ → ℕ,
        ∑ i ∈ Ico m n, |L F (i + 1) (f i) - L F i (f i)| ≤ B :=
  uniform_of_codes ⟨_, full 0⟩ (live full) (coordinate S) localD
    (fun x => learn _ (Coding.safe full x))

end Rati.LogicalInduction.Universal.Groups
