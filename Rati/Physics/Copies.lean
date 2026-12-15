/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Cartesian.PatternPhysics
import Rati.Physics.Decision

/-!
# Guessing which physical arrangement was installed

There are two initial conditions. In one, a program runs alongside a blank slot.
In the other, the same program is installed twice. The prior is 3/5 and 2/5.
Every invocation receives false as its local input. Answer true for single.

The evaluator is Rati's existing VM. A policy change replaces the common source
before the world is run. We separately specify the external payout circuit.
-/

namespace Rati.Physics.Copies
open Rati.Cartesian

abbrev Code := Prog 2
abbrev Output := Option Bool

def install (p : Code) (single : Bool) : WorldCode 2 :=
  pairWorld p (if single then .const false else p)

/-- The scorer sees the layout and the first slot. The installed program
receives only the VM input and whatever it can discover using VM instructions. -/
def actual : Experiment Code Bool (Bool × Output) :=
  ⟨fun p single => (single, runPiece (install p single) 2 false 0)⟩

def answer (p : Code) (single : Bool) : Output := (actual.run p single).2

/-- In the double world both runs see the same code, environment and input.
The VM supplies no implicit slot index to the executing program. -/
theorem double_agrees (p : Code) :
    runPiece (install p false) 2 false 1 = answer p false := rfl

/-- The double world pays a total of k on a correct guess. With k = 1
there is one shared prize. With k = 2 each correct run earns a unit. -/
def experiment (k : ℚ) : WeightedFrame (Bool × Output) where
  frame := actual.toFrame
  envFintype := inferInstanceAs (Fintype Bool)
  prior := fun s => if s then 3/5 else 2/5
  prior_nonneg := by intro s; cases s <;> norm_num
  prior_sum := by
    change (∑ b : Bool, if b then (3:ℚ)/5 else 2/5) = 1
    rw [Fintype.sum_bool]
    norm_num
  util := fun (s, o) => if o = some s then (if s then 1 else k) else 0

def guessSingle : Code := .const true
def guessDouble : Code := .const false
def inspect : Code := .not (.codeEq 0 1)

theorem score (k : ℚ) (p : Code) :
    (experiment k).eu p =
      3/5 * (if answer p true = some true then 1 else 0) +
      2/5 * (if answer p false = some false then k else 0) := by
  unfold WeightedFrame.eu
  change (∑ s : Bool, (if s then (3:ℚ)/5 else 2/5) *
    (if answer p s = some s then (if s then 1 else k) else 0)) = _
  rw [Fintype.sum_bool]
  simp

/-- This is a restriction on actual observations in this experiment.
Even some programs using simulation or code inspection may satisfy it. -/
def Blind (p : Code) : Prop := answer p true = answer p false

theorem blind_of_simFree {p : Code} (h : IsSimFree p) : Blind p :=
  simFree_world_indep (install p true) (install p false) 2 p h false

theorem blind_scores (k : ℚ) {p : Code} (h : Blind p) :
    (experiment k).eu p = 3/5 ∨ (experiment k).eu p = 2/5 * k ∨
    (experiment k).eu p = 0 := by
  rw [score, h]
  rcases answer p false with _ | ⟨_ | _⟩ <;> simp

theorem guesses (k : ℚ) :
    (experiment k).eu guessSingle = 3/5 ∧
    (experiment k).eu guessDouble = 2/5 * k := by
  rw [score, score]
  simp [show answer guessSingle true = some true from rfl,
        show answer guessSingle false = some true from rfl,
        show answer guessDouble true = some false from rfl,
        show answer guessDouble false = some false from rfl]

theorem threshold (k : ℚ) :
    (experiment k).eu guessSingle < (experiment k).eu guessDouble ↔ 3/2 < k := by
  rw [(guesses k).1, (guesses k).2]
  constructor <;> intro h <;> linarith

theorem blind_optima {p : Code} (h : Blind p) :
    (experiment 1).eu p ≤ (experiment 1).eu guessSingle ∧
    (experiment 2).eu p ≤ (experiment 2).eu guessDouble := by
  rw [(guesses 1).1, (guesses 2).2]
  constructor
  · rcases blind_scores 1 h with e | e | e <;> rw [e] <;> norm_num
  · rcases blind_scores 2 h with e | e | e <;> rw [e] <;> norm_num

/-- The identical external input does not entail ignorance of the layout. -/
theorem reads_layout : answer inspect true = some true ∧ answer inspect false = some false := by
  decide

theorem inspection_optimal (k : ℚ) (hk : 0 ≤ k) :
    (experiment k).IsGlobalOpt inspect ∧
    (experiment k).eu inspect = 3/5 + 2/5 * k := by
  have hit : (experiment k).eu inspect = 3/5 + 2/5 * k := by
    rw [score, reads_layout.1, reads_layout.2]
    simp
  refine ⟨fun p => ?_, hit⟩
  rw [hit, score k p]
  split_ifs <;> linarith

/-- Compute the two terms directly. The score identity links this executable
version to the sum over a finite environment used by WeightedFrame. -/
def value (k : ℚ) (p : Code) : ℚ :=
  3/5 * (if answer p true = some true then 1 else 0) +
  2/5 * (if answer p false = some false then k else 0)

/-- Compare the given alternatives against guessing single. -/
def plan (k : ℚ) := selectBest (value k) guessSingle

theorem plan_spec (k : ℚ) (ps : List Code) :
    plan k ps ∈ guessSingle :: ps ∧ ∀ q ∈ guessSingle :: ps,
      (experiment k).eu q ≤ (experiment k).eu (plan k ps) := by
  have eq : (experiment k).eu = value k := funext (score k)
  rw [eq]
  exact selectBest_spec (value k) guessSingle ps

private theorem scores (k : ℚ) (hk : 0 ≤ k) :
    value k guessSingle = 3/5 ∧ value k guessDouble = 2/5 * k ∧
      value k inspect = 3/5 + 2/5 * k := by
  have eq : (experiment k).eu = value k := funext (score k)
  rw [← eq]
  exact ⟨(guesses k).1, (guesses k).2, (inspection_optimal k hk).2⟩

theorem shared_blind : plan 1 [guessDouble] = guessSingle := by
  norm_num [plan, selectBest, scores 1 (by norm_num)]

theorem separate_blind : plan 2 [guessDouble] = guessDouble := by
  norm_num [plan, selectBest, scores 2 (by norm_num)]

theorem shared_inspect : plan 1 [guessDouble, inspect] = inspect := by
  norm_num [plan, selectBest, scores 1 (by norm_num)]

theorem separate_inspect : plan 2 [guessDouble, inspect] = inspect := by
  norm_num [plan, selectBest, scores 2 (by norm_num)]

/-- At depth three, a bounded probe can distinguish a fast blank from
a second probe. Wrapping the blank in a delay defeats this test. -/
def probe : Code := .not (.sim 1 1 .arg (.const true))

theorem probe_sensitive :
    runPiece (install probe true) 3 false 0 = some true ∧
    runPiece (install probe false) 3 false 0 = some false ∧
    runPiece (pairWorld probe (.delay 0 (.const false))) 3 false 0 = some false ∧
    runPiece (pairWorld probe (.delay 0 (.const false))) 3 false 1 = some false := by
  decide

end Rati.Physics.Copies
