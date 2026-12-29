/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDensityRank
import Rati.LogicalInduction.UniversalDensityDyadic
import Rati.LogicalInduction.UniversalSigned

/-!
# Two dictionary characterizations of order completeness

Identification can hold without density if the field is incomplete.
Conversely, density can hold while safe book prices have no extension
at all. Either universal implication, by itself, forces completeness.
It suffices to test small types with countably many worlds and books.
-/

namespace Rati.LogicalInduction.Universal.Dictionary

variable {Φ World R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {W : WorldStream World} {eval : World → Φ → R}

/-- When all observed positions are zero, density means resolution. -/
theorem resolves_of_zero_dense (h : Dense W eval (0 : Unit → Portfolio Φ R)) :
    Resolves W eval := by
  intro i q width ε pos
  obtain ⟨n, le, u, small⟩ := h i q 1 zero_le_one width ε pos
  exact ⟨n, le, by simpa [Finsupp.linearCombination_apply] using small⟩

variable [Archimedean R]

/-- Even testing countable observations of a language on countable
world sets detects all missing suprema. -/
theorem identification_iff_complete :
    (∀ (Φ World ι : Type) [Countable World] [Countable ι] (W : WorldStream World)
      (eval : World → Φ → R) (books : ι → Portfolio Φ R),
      (∀ i, (W.atDay i).Nonempty) → (∃ P, IsLogicalInductorStream W eval Set.univ P) →
      Determines W eval books → Dense W eval books) ↔ HasSuprema R := by
  constructor
  · intro test
    by_contra gap
    have obs : Determines Signed.stream (Signed.payoff R) (0 : Unit → Portfolio Dyadic.Claim R) :=
      fun _ _ h k _ => Signed.approaches gap h k
    have dense := test _ _ _ _ _ _ Signed.live ⟨_, Signed.zero_safe R⟩ obs
    exact Signed.not_resolves R (resolves_of_zero_dense dense)
  rintro lub _ _ _ _ _ _ _ _ live ⟨_, safe⟩
  exact (determines_iff (.inr lub) live safe).mp

/-- A dense dictionary with safe prices does not always give safety
on the full language over an incomplete price field. Even the weaker
claim that *some* safe full market exists would imply completeness. -/
theorem extension_iff_complete :
    (∀ (Φ World ι : Type) [Countable World] [Countable ι] (W : WorldStream World)
      (eval : World → Φ → R) (books : ι → Portfolio Φ R),
      (∀ i, (W.atDay i).Nonempty) → (∀ i, FiniteUpside (W.atDay i) eval Set.univ) →
      Persists W eval → Dense W eval books →
      (∃ Z, IsLogicalInductorStream W (payoff eval books) Set.univ Z) →
      ∃ P, IsLogicalInductorStream W eval Set.univ P) ↔ HasSuprema R := by
  constructor
  · intro test
    obtain ⟨dense, _, ⟨p, safe⟩, complete⟩ := Dyadic.full_density R
    have live : ∀ n, (Dyadic.worlds.atDay n).Nonempty := fun _ => ⟨∅, trivial⟩
    have keep : Persists Dyadic.worlds (Dyadic.eval R) :=
      ⟨0, 2, by norm_num, (Dyadic.balanced 0).persistsAt (by norm_num) (fun i _ => live i)⟩
    exact complete.mp (test _ _ _ _ _ _ live (fun i => finiteUpside_of_initial
      (fun x => Dyadic.bounded x) i) keep dense ⟨_, safe⟩)
  intro lub _ _ _ _ _ _ _ _ live cap keep dense safe
  exact (dense.exists_iff (.inr lub) live).mpr ⟨cap, keep, safe⟩

end Rati.LogicalInduction.Universal.Dictionary
