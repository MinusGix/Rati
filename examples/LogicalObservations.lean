/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactGameApproximate

/-!
# Three levels of access to today's prices

Every payoff is zero. One menu requires a single nonzero entry,
at an unspecified index. A second menu has just one claim and
permits arbitrarily small but strictly positive quotes.
-/

namespace LogicalObservationsExamples

open Rati.LogicalInduction

open Compact Compact.Game
open Compact.Game.Known

namespace Hidden

def spike (k : ℕ) (j : ℕ) : ℚ := if j = k then 1 else 0
def rows (_ : ℕ) := Set.range spike

#guard (List.range 5).map (spike 3) == [0, 0, 0, 1, 0]

theorem finite : FiniteQuotes rows := by
  refine Filter.Eventually.of_forall fun n j => ?_
  apply (show ({0, 1} : Set ℚ).Finite by simp).subset
  rintro _ ⟨_, ⟨i, rfl⟩, rfl⟩
  by_cases h : j = i <;> simp [spike, h]

theorem never (n) : (0 : ℕ → ℚ) ∉ rows n := by
  rintro ⟨j, eq⟩
  have h := congrFun eq j
  simp [spike] at h

theorem invisible (n) : (0 : ℕ → ℚ) ∈ hull (rows n) := by
  intro F
  let k := F.sup id + 1
  refine ⟨spike k, ⟨k, rfl⟩, fun j hj => ?_⟩
  have le : j ≤ F.sup id := Finset.le_sup (f := id) hj
  simp [spike, show j ≠ k from Nat.ne_of_lt (Nat.lt_succ_of_le le)]

theorem notClosed (n) : ¬ Panel.Grid (rows n) := by
  intro grid
  apply never n
  apply grid.closed
  intro F
  obtain ⟨p, hp, eq⟩ := invisible n F
  exact ⟨p, hp, fun _ h => (eq _ h).symm⟩

theorem observers : Observers worlds (pay 0) rows :=
  exact_iff.mpr ⟨fun _ => ⟨spike 0, 0, rfl⟩, Filter.Eventually.of_forall invisible⟩

theorem selects (C V : Type*) : Panel.Selects C V worlds (pay 0) rows :=
  (informed (observers_iff.mp observers)).select

theorem attack : ∃ z, IsCausal z ∧ Funded worlds (pay 0) z ∧ Defeats worlds (pay 0) rows z := by
  apply full_attack
  intro ok
  obtain ⟨n, hit⟩ := (viable_iff.mp ok).2.exists
  exact never n hit

theorem impossible : ¬ Panel.UniversalMarket worlds (pay 0) rows := by
  rintro ⟨P, fit, ok⟩
  obtain ⟨z, _, low, high⟩ := attack
  exact ok (z P) trivial ⟨⟨1, low P⟩, high P fit⟩

end Hidden

namespace Positive

def rows (_ : ℕ) := {p : Unit → ℚ | 0 < p ()}

theorem approximates (n) : (0 : Unit → ℚ) ∈ numeric (rows n) := by
  intro _ ε pos
  exact ⟨fun _ => ε, pos, fun _ _ => by simp [abs_of_pos pos]⟩

theorem distinct (n) : (0 : Unit → ℚ) ∉ hull (rows n) := by
  intro hit
  obtain ⟨p, fit, eq⟩ := hit {()}
  exact (show 0 < p () from fit).ne (eq () (Finset.mem_singleton_self _))

theorem adaptive : Panel.Joint worlds (pay 0) rows :=
  numeric_iff.mpr ⟨fun _ => ⟨fun _ => 1, by simp [rows]⟩, Filter.Eventually.of_forall approximates⟩

theorem attack : ∃ z, Legal .exact z ∧ Funded worlds (pay 0) z ∧ Defeats worlds (pay 0) rows z := by
  apply local_attack
  intro ok
  obtain ⟨n, hit⟩ := (viable_iff.mp ok).2.exists
  exact distinct n hit

theorem impossible : ¬ Observers worlds (pay 0) rows := by
  intro ok
  obtain ⟨z, legal, low, high⟩ := attack
  exact ok.answers.reject legal low high

end Positive

end LogicalObservationsExamples
