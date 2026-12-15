/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Bridge.Deadline

/-!
# Remembering how to interpret a timeout

The two delays are known but their assignment to opponents may be swapped.
A prior calibration record depends only on this assignment. Both opponents
remain possible for every assignment.
-/

namespace Rati.Bridge.ProgramChoice.Deadline

open Rati.Physics Rati.LogicalInduction.Decision

/-- A decoder can recover the best fixed move exactly when no FairBot
record can coincide with a cooperator record, even across layouts. -/
def varying {L O : Type} (signal : L → Opponent → O) :
    DecisionTask Unit (L × Opponent) O ActionPD where
  see := ⟨fun _ e => signal e.1 e.2⟩
  accepts _ e a := pay e.2 (install a) = pay e.2 .prudent

instance {L O : Type} (signal : L → Opponent → O) (q : Unit) (e : L × Opponent) :
    DecidablePred ((varying signal).accepts q e) :=
  fun a => inferInstanceAs (Decidable (pay e.2 (install a) = pay e.2 .prudent))

theorem varying_iff {L M O : Type} (signal : L → Opponent → O) (log : L → M) :
    (varying signal).Works (log ∘ Prod.fst) ↔
      ∀ i j, log i = log j → signal i .fair ≠ signal j .kind := by
  constructor
  · rintro ⟨read, ok⟩ i j same eq
    have hf : read (log i) () (signal i .fair) = .C :=
      (optimal_iff .fair _).mp (ok () (i, .fair))
    have hk : read (log j) () (signal j .kind) = .D :=
      (optimal_iff .kind _).mp (ok () (j, .kind))
    rw [same, eq, hk] at hf
    contradiction
  · intro disjoint
    classical
    refine ⟨fun m _ o => if ∃ i, log i = m ∧ signal i .fair = o then .C else .D, ?_⟩
    rintro _ ⟨j, w⟩
    apply (optimal_iff w _).mpr
    cases w with
    | fair => exact ite_eq_left ⟨j, rfl, rfl⟩
    | kind =>
      apply ite_eq_right
      rintro ⟨i, same, eq⟩
      exact disjoint i j same eq

namespace Setup

variable (s : Setup)

/-- Swap which type gets which execution time. The payoff table,
proof interface and external trial remain unchanged. -/
def layout (swap : Bool) : Setup :=
  if swap then { s with delay := fun
    | .fair => s.delay .kind
    | .kind => s.delay .fair }
  else s

abbrev uncertain (t : ℕ) := varying (fun b => (s.layout b).readout t)

private theorem cross (t : ℕ) (i j : Bool) :
    (s.layout i).readout t .fair = (s.layout j).readout t .kind ↔
      s.delivered t = false ∧
      t * s.simRate < min ((s.layout i).delay .fair + 2) ((s.layout j).delay .kind + 2) ∧
      t * s.proofRate < 3 := by
  have hp (b : Bool) : (s.layout b).probe t = s.probe t := by cases b <;> rfl
  have hs (b : Bool) : (s.layout b).simRate = s.simRate := by cases b <;> rfl
  have hr (b : Bool) : (s.layout b).proofRate = s.proofRate := by cases b <;> rfl
  simp only [readout, hp, hs, hr, Prod.mk.injEq, probe_same, simulation_same, search_same]

/-- Forgetting the calibration bit changes the simulation threshold from
the faster completion to the slower one. The other two channels do not
depend on this bit. -/
theorem timing_frontier {M : Type} [DecidableEq M] (log : Bool → M) (t : ℕ) :
    (s.uncertain t).Works (log ∘ Prod.fst) ↔
      s.delivered t = true ∨ 3 ≤ t * s.proofRate ∨
      (if log false = log true then max (s.delay .fair + 2) (s.delay .kind + 2)
       else min (s.delay .fair + 2) (s.delay .kind + 2)) ≤ t * s.simRate := by
  unfold uncertain
  rw [varying_iff]
  simp only [Ne, cross, Bool.forall_bool]
  by_cases same : log false = log true
  · simp only [same, layout, ↓reduceIte, Bool.false_eq_true]
    grind
  · simp only [same, Ne.symm same, layout, ↓reduceIte, Bool.false_eq_true]
    grind

end Setup

end Rati.Bridge.ProgramChoice.Deadline
