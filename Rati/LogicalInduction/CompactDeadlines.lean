/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactSamples

/-!
# Deadlines for witnessing an unbounded downside

One may search all worlds for a loss if its deadline is fixed in
advance and the table of marks on each date reads finitely many
inputs. No bound on the number of plausible worlds is assumed.
-/

namespace Rati.LogicalInduction.Compact

open Finset

variable {C V I World R : Type*} [LinearOrder R] [Neg R]
variable {T : Table C V I World R} {menu : C → Finset V} {b : I → R}
  {L : I → R → Set (ℕ × World)} {x : C → V}

def Daily (T : Table C V I World R) : Prop := ∀ i n, Reads (T i n)

omit [LinearOrder R] [Neg R] in
theorem Daily.pointwise (read : Daily T) : Pointwise T := by
  intro i z
  exact (read i z.1).map fun e => (z.2 ∈ e.live, e.mark z.2)

def byDate (d : I → R → ℕ) (i : I) (a : R) : Set (ℕ × World) := {z | z.1 ≤ d i a}

theorem Trials.enlarge {M : I → R → Set (ℕ × World)}
    (ok : Trials menu T b L) (le : ∀ i a, L i a ⊆ M i a) : Trials menu T b M := by
  intro S F
  obtain ⟨x, yes, legal⟩ := ok S F
  refine ⟨x, fun q hq live => ?_, legal⟩
  rcases yes q hq live with cap | ⟨z, hz, loss⟩
  · exact .inl cap
  exact .inr ⟨z, le _ _ hz, loss⟩

theorem timed {d : I → R → ℕ} (read : Daily T) (ok : Trials menu T b (byDate d)) :
    ∃ x, Allowed menu x ∧ Safe T x := by
  refine safe_of_trials ok fun q x _ fail => ?_
  obtain ⟨F, good⟩ := Reads.finite (read q.who)
    (insert q.date (range (d q.who q.budget + 1))) x
  refine ⟨F, fun y eq => reject fail ?_ ?_⟩
  · simp only [observe, good y eq _ (mem_insert_self ..)]
  intro z hz
  have date : z.1 ∈ range (d q.who q.budget + 1) := mem_range.mpr (Nat.lt_succ_of_le hz)
  simp only [observe, good y eq _ (mem_insert_of_mem date)]

variable [Zero R]

/-- The same ceiling serves all proposed budgets of one trader. -/
theorem deadlines_iff (read : Daily T) :
    (∃ x, Allowed menu x ∧ Safe T x) ↔
      ∃ (b : I → R) (d : I → R → ℕ), Trials menu T b (byDate d) := by
  constructor
  · intro safe
    obtain ⟨b, F, _, ok⟩ := (samples_iff read.pointwise).mp safe
    refine ⟨b, fun i a => (F i a).sup Prod.fst, ok.enlarge ?_⟩
    exact fun _ _ _ hz => le_sup (f := Prod.fst) hz
  rintro ⟨_, _, ok⟩
  exact timed read ok

end Rati.LogicalInduction.Compact
