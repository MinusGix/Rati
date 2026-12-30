/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupUniform
import Rati.LogicalInduction.UniversalGroupPartition

/-!
# Persistent supports must be grouped

A shrinking stream may contain temporary worlds outside the fixed
support family. The coding argument only needs these worlds to preserve
the safety of the coded prices and the range bound on individual claims.
Symmetry and the unit cube give both properties when the allowed worlds
remain possible. No singleton supports are required.
-/

namespace Rati.LogicalInduction.Universal.Groups

/-- It suffices to learn the dyadic codes. The learner need not succeed
on any other input to force a grouping. -/
theorem grouped_of_codes {S : Set (Finset ℕ)} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
    {W : WorldStream (ℕ → R)} {L : (ℕ → R) → Market ℕ R}
    (base : S.Nonempty) (live : ∀ i, (W.atDay i).Nonempty)
    (width : ∀ i j, Spread (W.atDay i) eval (Finsupp.single j 1) 2)
    (loc : Local L)
    (learn : ∀ x : Coding.Code S,
      IsLogicalInductorStream W eval Set.univ (L (Coding.price R x)) ∧
        Approaches W eval (fun _ => Coding.price R x) (L (Coding.price R x))) :
    Grouped S :=
  grouped_of_uniform_nonempty base (uniform_of_codes base live width loc learn)

/-- A learner reading only a finite prefix of each target at each date
can recover every safe constant price only if the persistent supports
meet uniformly few finite groups. -/
theorem grouped_of_local {S : Set (Finset ℕ)} {R : Type*}
    [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
    {W : WorldStream (ℕ → R)} {L : (ℕ → R) → Market ℕ R}
    (base : S.Nonempty) (kept : ∀ i, (stream R S).atDay i ⊆ W.atDay i)
    (cube : ∀ i, ∀ w ∈ W.atDay i, ∀ j, |w j| ≤ 1)
    (symm : ∀ i, ∀ w ∈ W.atDay i, -w ∈ W.atDay i)
    (loc : Local L)
    (learn : ∀ p, IsLogicalInductorStream W eval Set.univ (fun _ => p) →
      IsLogicalInductorStream W eval Set.univ (L p) ∧ Approaches W eval (fun _ => p) (L p)) :
    Grouped S := by
  refine grouped_of_codes (W := W) base (fun i => ⟨_, kept i (Coding.zero_mem base i)⟩)
    ?_ loc (fun x => learn _ (Coding.safe_on base kept cube symm x))
  intro i j w hw v hv
  simp only [eval, id_eq, value_single, one_mul]
  linarith only [(abs_le.mp (cube i w hw j)).2, (abs_le.mp (cube i v hv j)).1]

end Rati.LogicalInduction.Universal.Groups
