/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementIntervalCriterion

/-!
# When exactly two trades are needed

Both extremes must be live on every day. Other worlds may have
intermediate payoffs and disappear over time.
-/

namespace LogicalIntervalExamples

open Rati.LogicalInduction

open Compact Announcement Interval

variable {World : Type*} {W : WorldStream World} {v : World → Unit → ℚ}
  (span : ∀ i, Spans (W.atDay i) v)

include span

example (n) : Wins W v (menu (1/4) (3/4)) n (3/4, 0) ∧
    ¬ Within W v (menu (1/4) (3/4)) 1 n (3/4, 0) := by
  apply (strict_delay (by constructor <;> norm_num) span (by norm_num) n).mpr
  norm_num

example (n) : Within W v (menu (1/4) (3/4)) 2 n (3/4, 0) := by
  apply two_turn (c := 3/4) (by constructor <;> norm_num) (by norm_num)
    span (by norm_num) (by simp) <;> norm_num [cash]

example (n) : ¬ Wins W v (menu (1/5) (3/4)) n (3/4, 0) := by
  apply (cash_iff (by constructor <;> norm_num) span (by norm_num) n).mpr
  norm_num

example (n) : ¬ Wins W v (menu (1/2) (1/2)) n (1/2, 0) := by
  apply (cash_iff (by constructor <;> norm_num) span (by norm_num) n).mpr
  norm_num

example {l h : ℚ} (band : Band l h) (n) {g : BooleanFrontier.Gamble Unit ℚ}
    (room : 0 < mark g 0 ∧ 0 < mark g 1) :
    Wins W v (menu l h) n g ↔ Within W v (menu l h) 2 n g :=
  two_iff band span room n

end LogicalIntervalExamples
