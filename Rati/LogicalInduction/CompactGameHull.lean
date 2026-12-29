/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameCausal
import Rati.LogicalInduction.CompactReadsChoice

/-!
# Completing a price menu under finite agreement

A price row belongs to the completion when every finite set of
its entries occurs together on an allowed row. For countable
languages, the game on the completed rows admits a total local
choice of moves, including at prices outside that completion.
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

variable {z u : Strategy Φ} {mode : View Φ} {A : Set (Φ → ℚ)} {b : Gamble Φ ℚ}

def hull (A : Set (Φ → ℚ)) : Set (Φ → ℚ) :=
  {p | ∀ F : Finset Φ, ∃ q ∈ A, ∀ j ∈ F, p j = q j}

def complete (D : ℕ → Set (Φ → ℚ)) := fun i => hull (D i)

theorem subset_hull : A ⊆ hull A := fun p hp _ => ⟨p, hp, fun _ _ => rfl⟩

theorem hull_closed (p) (fit : ∀ F : Finset Φ, ∃ q ∈ hull A, ∀ j ∈ F, q j = p j) :
    p ∈ hull A := by
  intro F
  obtain ⟨q, hq, same⟩ := fit F
  obtain ⟨r, hr, next⟩ := hq F
  exact ⟨r, hr, fun j hj => (same j hj).symm.trans (next j hj)⟩

@[simp] theorem hull_hull (A : Set (Φ → ℚ)) : hull (hull A) = hull A := by
  refine Set.Subset.antisymm (fun p hp => hull_closed p fun F => ?_) subset_hull
  obtain ⟨q, fit, same⟩ := hp F
  exact ⟨q, fit, fun j hj => (same j hj).symm⟩

theorem hull_grid (finite : ∀ j, ((fun p : Φ → ℚ => p j) '' A).Finite) :
    Panel.Grid (hull A) := by
  refine ⟨fun j => (finite j).subset ?_, hull_closed⟩
  rintro _ ⟨p, hp, rfl⟩
  obtain ⟨q, hq, eq⟩ := hp {j}
  exact ⟨q, hq, (eq j (mem_singleton_self j)).symm⟩

theorem hull_pick [Countable Φ] (A : Set (Φ → ℚ)) : CanPick .exact (hull A) := by
  classical
  intro a good next
  suffices ∃ pick, Reads pick ∧ ∀ p, Valid (hull A) a good p (pick p) by
    obtain ⟨pick, read, ok⟩ := this
    exact ⟨pick, ⟨fun _ => read, fun _ _ lim => lim.1.elim⟩, ok⟩
  apply Reads.choice_iff.mpr
  intro p
  by_cases fit : p ∈ hull A
  · obtain ⟨b, hb, cheap⟩ := next p fit
    refine ⟨a.2.support ∪ b.2.support, some ⟨b, hb⟩, fun q agree => ?_⟩
    have eq (v : Gamble Φ ℚ) (sub : v.2.support ⊆ a.2.support ∪ b.2.support) :
        value v p = value v q :=
      congrArg (v.1 + ·) (Universal.value_congr fun j hj => agree j (sub hj))
    change value b q < value a q
    rwa [← eq a subset_union_left, ← eq b subset_union_right]
  have bad : ∃ F : Finset Φ, ∀ q ∈ hull A, ¬ (∀ j ∈ F, p j = q j) := by
    by_contra! ok
    exact fit (hull_hull A ▸ (show p ∈ hull (hull A) from ok))
  obtain ⟨F, no⟩ := bad
  exact ⟨F, none, fun q agree mem => no q mem agree⟩

theorem on_completion (fit : Panel.Fits D P) : Panel.Fits (complete D) P :=
  fun n => subset_hull (fit n)

theorem local_attack [Countable Φ] (bad : ¬ Viable W eval (complete D)) :
    ∃ z, Legal .exact z ∧ Funded W eval z ∧ Defeats W eval D z := by
  obtain ⟨z, legal, low, high⟩ := attack_of_pick
    (Filter.Eventually.of_forall fun i => hull_pick (D i)) bad
  exact ⟨z, legal, low, fun P fit => high P (on_completion fit)⟩

end Game

end Rati.LogicalInduction.Compact
