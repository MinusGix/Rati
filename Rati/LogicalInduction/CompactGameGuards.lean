/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameReports
import Rati.LogicalInduction.CompactGameFirst
import Rati.LogicalInduction.CompactGamePick

/-!
# Choosing an affordable switch using price reports

A countable subfamily of guards covers all price rows. Besides
profitable switches it contains every finite exclusion certificate.
Exclusions must be available on invalid rows as well, to keep the
observer total and the order affordable on every history.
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

variable [Countable Φ]

theorem can_pick (R : Reports Φ I X) (A : Set (Φ → ℚ)) :
    CanPick R.view (R.closure A) := by
  classical
  intro a good next
  let J := Finset (Fact Φ I X) ⊕ {b // good b}
  let test (k : J) (p : Φ → ℚ) := match k with
    | .inl F => R.satisfies p F ∧ ¬ ∃ q ∈ A, R.satisfies q F
    | .inr b => value b.1 p < value a p
  have read (k) : Reads (test k) := by
    cases k with
    | inl F => exact (R.satisfies_reads F).map fun yes => yes ∧ ¬ ∃ q ∈ A, R.satisfies q F
    | inr b => exact R.holds_reads (.inl (b.1, a))
  have keep (k p v) (lim : R.view.Limit p v) (ok : test k p) : ∀ᶠ r in v, test k r := by
    cases k with
    | inl F => exact (all lim (S := F) ok.1).mono fun _ h => ⟨h, ok.2⟩
    | inr b => exact lim.2 b.1 a ok
  have covers (p) : ∃ k, test k p := by
    by_cases fit : p ∈ R.closure A
    · obtain ⟨b, hb, cheap⟩ := next p fit
      exact ⟨.inr ⟨b, hb⟩, cheap⟩
    have miss : ∃ F, R.satisfies p F ∧ ¬ ∃ q ∈ A, R.satisfies q F := by
      by_contra bad
      exact fit (fun F pass => of_not_not fun no => bad ⟨F, pass, no⟩)
    obtain ⟨F, h⟩ := miss
    exact ⟨.inl F, h⟩
  obtain ⟨pick, run, pass⟩ := choose_cover test read keep covers
  let plan : J → Option {b // good b} := Sum.elim (fun _ => none) some
  refine ⟨_, run.map plan, fun p => ?_⟩
  have valid (k) (ok : test k p) : Valid (R.closure A) a good p (plan k) := by
    cases k with
    | inl F => exact fun hit => ok.2 (hit F ok.1)
    | inr _ => exact ok
  exact valid _ (pass p)

end Reports

end Game

end Rati.LogicalInduction.Compact
