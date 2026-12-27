/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueSlack
import Rati.Condensation.ParityParallelMinimum

/-!
# The value of a reply and the cost of the agreement gate
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Local TwoReader

variable (n : Noise)

open Priority.Diagonal in
/-- A single reply strictly improves the best simultaneous cost
at every noise between perfect agreement and independence. -/
theorem beats_separate : value n < Parallel.value n := by
  rw [Parallel.value,lt_min_iff]
  refine ⟨below_bit n,?_⟩
  rcases le_or_gt (binEntropy n.p) (balancedCost n) with high|low
  · exact (below_bit n).trans_le high
  have pos := (balanced_mem n).1
  have small := balanced_lt_one n
  exact slack_reply n ⟨pos,small⟩ ⟨pos.le,small⟩ low le_rfl
    (discount n pos ⟨pos,small.le⟩) (balanced_joint n).le

theorem value_marks :
    ∃ q ∈ Icc (0 : ℝ) 1, ∃ r ∈ Icc (0 : ℝ) 1, Priority.cost n.p q r = value n := by
  obtain ⟨q,a,r,b,h⟩ := (budget_iff n).mp ((le_iff n).mp le_rfl)
  exact ⟨q,a,r,b,(maxExcess_le.mpr h).antisymm (lower_marks n a b)⟩

theorem gate_strict (low : n.p < star.p) : binEntropy n.p / 2 < value n := by
  obtain ⟨q,a,r,b,h⟩ := value_marks n
  exact (lower_before n low a b).trans_eq h

theorem after_star (high : star.p ≤ n.p) : value n = pinScore n := by
  have root := pinScore_pinned n high
  obtain ⟨q,a,r,b,h⟩ := value_marks n
  exact ((lower_marks n (Ico_subset_Icc_self (first_spec n root.1).1)
    (Ico_subset_Icc_self (second_spec n root.1).1)).trans_eq root.value).antisymm
      ((root.lower a b).trans_eq h)

theorem gate_formula : pinScore n = min (binEntropy n.p / 2) (value n) := by
  rcases lt_or_ge n.p star.p with low|high
  · rw [pinScore_before n low.le,min_eq_left (gate_strict n low).le]
  rw [after_star n high,min_eq_right (pinScore_pinned n high).1.2]

end Rati.Condensation.NoisyParity.Masks.Dialogue
