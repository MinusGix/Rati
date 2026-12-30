/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactDecisionFormula
import Rati.LogicalInduction.BooleanFrontierFourValued

/-!
# Two distinct open frontiers in four-valued logic

Every atom eventually receives positive and negative support.
Which menus are needed before that happens? A world can still
lack some support, or it can lack both signs for the same atom.
These are different conditions. An induction on syntax reduces
both questions about all four observations to atomic tests.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Support

open FourValued FourValued.Observation
open Decision (Frontier Palette Decides orient Both)
open Risk (Classifies)

variable {α C V : Type*} {A : Set ℚ} {release : ℕ → Set (Formula α)} {n : ℕ}

abbrev stream (release : ℕ → Set (Formula α)) := (system release).stream

def EventuallyBoth (release : ℕ → Set (Formula α)) :=
  ∀ i, ∃ n, ∀ w ∈ (stream release).atDay n, w i = (true, true)

def Missing (release : ℕ → Set (Formula α)) :=
  ∀ n, ∃ i, ∃ w ∈ (stream release).atDay n, w i ≠ (true, true)

def Gap (release : ℕ → Set (Formula α)) :=
  ∀ n, ∃ i, ∃ w ∈ (stream release).atDay n, w i = (false, false)

def truth (w : α → State) (j : Claim α) := FourValued.observe (interpret w j.1) j.2

def result (j : Claim α) := FourValued.observe (true, true) j.2

def positiveOnly (w : α → State) (x : Formula α) := (interpret w x).1

theorem live (release : ℕ → Set (Formula α)) (n : ℕ) : ((stream release).atDay n).Nonempty :=
  ⟨_, Set.mem_iInter.mp (((system release).mem_limit _).mpr (survives release)) n⟩

theorem formula (done : EventuallyBoth release) (x : Formula α) :
    ∃ n, ∀ w ∈ (stream release).atDay n, interpret w x = (true, true) := by
  have localRule := Decision.Formula.identity Prod.swap combine FourValued.observe
  have atoms : Decision.Formula.Learns (stream release) Eq id (fun _ => (true, true)) := done
  obtain ⟨n, settled⟩ := Decision.Formula.related localRule atoms x
  exact ⟨n, fun w hw => (settled w hw).trans (all_both x)⟩

theorem decides (done : EventuallyBoth release) : Decides (stream release) truth result := by
  intro j
  obtain ⟨n, settled⟩ := formula done j.1
  exact ⟨n, fun w hw => by rw [truth, settled w hw, result]⟩

theorem positives (done : EventuallyBoth release) :
    Decides (stream release) positiveOnly (fun _ => true) := by
  intro x
  obtain ⟨n, settled⟩ := formula done x
  exact ⟨n, fun w hw => congrArg Prod.fst (settled w hw)⟩

theorem positive_iff :
    Frontier (stream release) positiveOnly (fun _ => true) true ↔ Missing release := by
  constructor
  · intro frontier n
    obtain ⟨x, _, w, live, low⟩ := frontier n
    by_contra! none
    have eq : w = fun _ => (true, true) := funext fun i => none i w live
    exact low (eq ▸ congrArg Prod.fst (all_both x))
  intro lack n
  obtain ⟨i, w, hw, diff⟩ := lack n
  by_cases yes : (w i).1 = true
  · exact ⟨.neg (.atom i), rfl, w, hw, fun no => diff (Prod.ext yes no)⟩
  exact ⟨.atom i, rfl, w, hw, yes⟩

theorem true_iff : Frontier (stream release) truth result true ↔ Missing release := by
  constructor
  · intro frontier n
    obtain ⟨j, _, w, live, low⟩ := frontier n
    by_contra! none
    have eq : w = fun _ => (true, true) := funext fun i => none i w live
    exact low (by rw [truth, eq, all_both, result])
  intro lack n
  obtain ⟨x, _, w, hw, low⟩ := positive_iff.mpr lack n
  exact ⟨(x, positive), rfl, w, hw, low⟩

/-- An assignment without gaps is closed under all three operations. -/
theorem no_gap {w : α → State} (all : ∀ i, w i ≠ (false, false)) (x : Formula α) :
    interpret w x ≠ (false, false) := by
  refine PropExpr.invariant w Prod.swap combine (fun s => s ≠ (false, false)) all ?_ ?_ x
  · rintro ⟨a, b⟩ ne
    cases a <;> cases b <;> simp_all
  rintro c ⟨a, b⟩ ⟨d, e⟩ left right
  cases c <;> cases a <;> cases b <;> cases d <;> cases e <;> simp_all [combine]

theorem false_iff : Frontier (stream release) truth result false ↔ Gap release := by
  constructor
  · intro frontier n
    obtain ⟨⟨x, o⟩, no, w, hw, diff⟩ := frontier n
    cases o <;> try contradiction
    have absent : interpret w x = (false, false) := by
      change FourValued.observe (interpret w x) neither ≠ false at diff
      have bothZero : (interpret w x).1 = false ∧ (interpret w x).2 = false := by
        simpa [FourValued.observe] using diff
      exact Prod.ext bothZero.1 bothZero.2
    by_contra! none
    exact no_gap (fun i => none i w hw) x absent
  intro gap n
  obtain ⟨i, w, hw, empty⟩ := gap n
  exact ⟨(.atom i, neither), rfl, w, hw, by
    simp [truth, result, interpret, FourValued.observe, PropExpr.fold, empty]⟩

end Support

end Rati.LogicalInduction.Compact
