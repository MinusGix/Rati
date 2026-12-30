/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchSelection

/-!
# An executable rational selector

On the all-false path only expert one quotes the limiting value.
The selector initially publishes the out-of-range price two, switches
experts on day two, and accepts the final budget on day three.
-/

namespace BranchSelectionExamples

open Rati.LogicalInduction Universal Universal.Interval Branching

def tape : Path := fun _ => false

def family (j : ℕ) : Rule (Unit → ℚ) :=
  fun _ _ => payoff (if j = 1 then 1 / 6 else (j : ℚ) + 2)

theorem family_online (j : ℕ) : Online (family j) := fun _ _ _ _ => rfl

theorem online : Online (Selection.market family) := Selection.market_online family_online

def quote (v : List Bool) : ℚ := Selection.program family v

theorem quote_eq (x : Path) (n : ℕ) :
    quote (Effective.history x n) = Selection.market family x n () :=
  Selection.program_eq family_online x n

#guard (List.range 7).map (Selection.index family tape) = [0, 1, 2, 3, 3, 3, 3]
#guard (List.range 5).map (fun n => quote (List.replicate n false)) = [2, 2, 1 / 6, 1 / 6, 1 / 6]

private theorem centers (i : ℕ) : center ℚ tape i = 1 / 6 + 2 / 3 * radius ℚ i := by
  induction i with
  | zero => norm_num [center, radius]
  | succ i ih =>
    rw [center, ih, radius_succ]
    simp only [tape, Bool.false_eq_true, ↓reduceIte]
    ring

theorem score (n : ℕ) : Selection.spent tape (family 1 tape) n = 4 / 9 - 8 / 9 * radius ℚ n := by
  have each (i : ℕ) : Selection.loss tape (family 1 tape) i = 2 / 3 * radius ℚ i := by
    simp only [Selection.loss, revision, family, ↓reduceIte, payoff, sub_self, abs_zero,
      zero_div, zero_add, centers, sub_add_cancel_left, abs_neg]
    exact abs_of_pos (by have := radius_pos ℚ i; positivity)
  unfold Selection.spent
  induction n with
  | zero => norm_num [radius]
  | succ n ih => rw [Finset.sum_range_succ, ih, each, radius_succ]; ring

theorem settled : ∀ n ≥ 3, Selection.index family tape n = 3 := by
  have cap : ∀ n, Selection.spent tape (family 1 tape) n ≤ ((1 : ℕ) : ℚ) := by
    intro n
    rw [score, Nat.cast_one]
    linarith [radius_pos ℚ n]
  have step : Selection.index family tape 3 = 3 := by decide +kernel
  intro n hn
  exact le_antisymm (Selection.index_le (b := 1) (j := 1) cap n)
    (step.ge.trans (Selection.index_mono family tape hn))

theorem safe : IsLogicalInductorStream (stream ℚ tape) payoff Set.univ
    (Selection.market family tape) :=
  Selection.Settles.safe (k := 3) ⟨3, settled⟩

end BranchSelectionExamples
