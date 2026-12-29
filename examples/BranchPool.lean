/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchPoolSharp

/-!
# Equal priors on the two interior experts

After the first left turn, the learner retains five eighths of its
initial balance. The smaller endpoint reserve falls to three sixteenths,
so the exact gross wealth bound at that horizon is sixteen thirds.
Over the entire history it rises to twelve.
-/

namespace BranchPoolExamples

open Rati.LogicalInduction Universal Universal.Interval Branching Branching.Pool
open Branching.Pool.Sharp

def prices : Market Unit ℚ := market (expert ℚ) (prior (1/2)) down

#guard (List.range 4).map (fun n => prices n ()) = [1/2, 1/5, 23/136, 347/2080]
#guard balance (rates down prices) 1 = 5/8
#guard standing down prices 1 = 3/16

theorem second_day (G : ℚ) :
    GrossAt (stream ℚ down) payoff prices 1 G ↔ 16/3 ≤ G := by
  have h := gross_learner (p := (1/2 : ℚ)) (by norm_num) (by norm_num) 1 G
  norm_num [residual] at h
  exact h

theorem all_days (G : ℚ) :
    WealthAt (stream ℚ down) payoff prices 0 (G - 1) ↔ 12 ≤ G := by
  have h := Sharp.wealth_iff (p := (1/2 : ℚ)) (by norm_num) (by norm_num) G
  norm_num at h
  exact h

end BranchPoolExamples
