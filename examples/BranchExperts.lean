/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchExperts
import Rati.LogicalInduction.BranchSwitches

/-!
# A two-expert market with an initially misleading prior

The first expert predicts true with prior weight three. The second
predicts the last bit, defaulting to false, with weight one. After two
false observations the majority switches. The same price program has a
wealth guarantee on every path with a bounded number of turns.
-/

namespace BranchExpertExamples

open Rati.LogicalInduction Universal Universal.Interval Branching Branching.Odds
open Branching.Experts Branching.Effective

def expert (j : Bool) : Rule Bool := if j then (fun _ _ => true) else echo

def prior (j : Bool) : ℚ := if j then 3 else 1

def quote (v : List Bool) : ℚ := publish ℚ (code expert prior 0 v) ()

def sample (n : ℕ) := List.replicate n false

#guard (List.range 4).map (fun i => program expert prior (sample i)) = [true, true, false, false]
#guard weight expert prior (fun _ => false) 2 true = 3 / 4
#guard errors (vote expert prior) (fun _ => false) 6 = 2
#guard code expert prior 0 (sample 2) = List.replicate 5 false
#guard (List.range 3).map (fun i => quote (sample i)) = [3 / 4, 21 / 64, 171 / 1024]

theorem online (i : Bool) : Online (expert i) := by
  cases i
  · exact echo_online
  · exact fun _ _ _ _ => rfl

private theorem nonneg (i : Bool) : 0 ≤ prior i := by
  cases i <;> norm_num [prior]

theorem turns_wealth {x : Path} {d : ℕ} (fit : x ∈ turns d) (k : ℕ) :
    WealthAt (stream ℚ x) payoff (market ℚ expert prior k x) 0
      (6 * (1 + (1 / 4 : ℚ) ^ k) * 5 ^ (5 * (2 + d) / 2) - 1) := by
  apply wealth (b := 2) (d := d) online nonneg
  intro n
  exact ⟨false, by norm_num [prior], by norm_num [Fintype.sum_bool, prior], fit n⟩

theorem turns_safe {x : Path} {d : ℕ} (fit : x ∈ turns d) (k : ℕ) :
    IsLogicalInductorStream (stream ℚ x) payoff Set.univ (market ℚ expert prior k x) :=
  safe (j := false) (d := d) online nonneg (by norm_num [prior]) fit k

end BranchExpertExamples
