/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameThin

/-!
# Reducing a countable derived language to original questions

If the answers to a countable family of new questions follow
locally from old facts, then some countable subfamily of the old
questions already determines the new ones at every price.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game

open BooleanFrontier
open Barrier (Family Solvent)
open Universal (FiniteUpside)

variable {Φ World C V : Type*} {W : WorldStream World} {eval : World → Φ → ℚ}
  {D : ℕ → Set (Φ → ℚ)} {P Q : Market Φ ℚ} {T : Trader Φ ℚ} {f g : Family Φ}
  {n i m : ℕ} {p : Φ → ℚ} {K : ℚ} {a : Gamble Φ ℚ}
  {c : ℚ}

open Filter

variable {I X : Type*} {A : Set (Φ → ℚ)} {u : Ultrafilter (Φ → ℚ)}

namespace Reports

variable {R : Reports Φ I X} {S : Finset (Fact Φ I X)} {x : Fact Φ I X}

variable [Countable Φ] {J Y : Type*} {B : Reports Φ J Y}

theorem Determines.for_one (h : R.Determines B) (j : J) :
    ∃ K : Set I, K.Countable ∧ ∀ L ⊇ K, ∀ p,
      p ∉ (R.restrict L).closure (B.alternatives p j) := by
  let forces (F : Finset (Fact Φ I X)) :=
    ∀ p q, R.satisfies p F → R.satisfies q F → B.ask j p = B.ask j q
  let cert (F : Finset (Fact Φ I X)) (p) := forces F ∧ R.satisfies p F
  have read (F) : Reads (cert F) := (R.satisfies_reads F).map (fun ok => forces F ∧ ok)
  have prove (p) : ∃ F, cert F p := by
    obtain ⟨F, pass, all⟩ := h p j
    exact ⟨F, fun _ _ l r => (all _ l).trans (all _ r).symm, pass⟩
  obtain ⟨T, small, covers⟩ := Reads.thin read
  refine ⟨⋃ F ∈ T, (uses F : Set I), small.biUnion (fun F _ => (uses F).countable_toSet),
    fun L larger p inside => ?_⟩
  obtain ⟨F, hF, const, pass⟩ := covers p (prove p)
  obtain ⟨v, lim, fit⟩ := closure_iff.mp inside
  have incl (i) (hi : i ∈ uses F) : i ∈ L := larger (Set.mem_biUnion hF hi)
  obtain ⟨r, miss, holds⟩ := (fit.and (remember incl lim pass)).exists
  exact miss (const r p holds pass)

theorem Determines.reduce [Countable J] (h : R.Determines B) :
    ∃ K : Set I, K.Countable ∧ (R.restrict K).Determines B := by
  choose K small keep using h.for_one
  refine ⟨⋃ j, K j, Set.countable_iUnion small, determines_iff_separated.mpr ?_⟩
  exact fun p j => keep j _ (fun _ hj => Set.mem_iUnion_of_mem j hj) p

end Reports

end Game

end Rati.LogicalInduction.Compact
