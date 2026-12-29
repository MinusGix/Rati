/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSupportNames

/-!
# A new name can change which menus work

At date n both signs of support for atom n are announced.
The observations of unseen atoms are unrestricted. Positive
support alone needs a dense interval near one. Trading four
named observations with the same menu requires both endpoints,
even though all four already have exact definitions.
-/

namespace LogicalNamingExamples

open Rati.LogicalInduction
open Compact Compact.Support
open FourValued FourValued.Observation

def reports (n : ℕ) : Set (Formula ℕ) := {.atom n, .neg (.atom n)}

abbrev evidence := system reports

theorem decisions : EventuallyBoth reports := by
  intro i
  refine ⟨i, fun w hw => Prod.ext ?_ ?_⟩
  · exact hw (.atom i) ⟨i, le_rfl, .inl rfl⟩
  exact hw (.neg (.atom i)) ⟨i, le_rfl, .inr rfl⟩

def partialWorld (n i : ℕ) := (decide (i ≤ n), decide (i ≤ n))

theorem unobserved : Gap reports := by
  intro n
  refine ⟨n+1, partialWorld n, ?_, by simp [partialWorld]⟩
  rintro x ⟨i, hi, released⟩
  change x = .atom i ∨ x = .neg (.atom i) at released
  rcases released with rfl | rfl <;>
    simp [partialWorld, system, interpret, PropExpr.fold, hi]

def sample : Market (Formula ℕ) ℚ := fun _ _ => 3 / 4

#guard (names.market sample 0 (.atom 1, positive)) == 3/4
#guard (names.market sample 0 (.atom 1, neither)) == 1/4
#guard truth (partialWorld 0) (.atom 1, neither)
#guard !(truth (partialWorld 1) (.atom 1, neither))

/-- The same calendar has no market safe against all schedules. -/
theorem unrestricted :
    ¬ ∃ P, IsLogicalInductorStream evidence.stream evidence.eval Set.univ P := by
  rw [FourValued.unrestricted_iff_finite_atoms reports (by intro n; unfold reports; simp)]
  exact fun h => (Set.infinite_univ (α := ℕ)) (Set.finite_univ_iff.mpr h)

theorem definitions_work (e : ℕ → Adaptive.Policy (Claim ℕ)) :
    ∃ P : Market (Formula ℕ) ℚ, Risk.Fits (fun _ _ => asymmetric) P ∧
      Protects evidence.stream evidence.eval (fun k => (e k).toTrader) (names.market P) := by
  obtain ⟨P, _, fit, safe⟩ := definitions (C := ℕ) (V := Bool)
    decisions (positive_ok _) (e := fun _ => e) (fun _ _ _ => Reads.const _)
  exact ⟨P (fun _ => true), fit _, safe _⟩

theorem pricing_every_name_fails :
    (∀ b, Decision.bit b ∈ asymmetric) ∧
    ∃ q, Risk.Backed evidence.stream evidence.eval q ∧
      Risk.Forces evidence.stream evidence.eval (fun _ _ => asymmetric) q :=
  ⟨endpoints, names_fail decisions unobserved⟩

theorem all_menus (A : Set ℚ) :
    Risk.Joint evidence.stream evidence.eval (fun _ _ => A) ↔ Decision.Both A :=
  (all_open (C := ℕ) (V := Bool) decisions unobserved).2.1

end LogicalNamingExamples
