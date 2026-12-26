/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySymmetric
import Rati.Condensation.ParityParallelTransition

/-!
# Comparing joint and separate encoding at one pair
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal

variable (n : Noise)

/-- Joint encoding with a common binary law adds exactly the gate
to the separate-message answer, even though the separate senders
can choose arbitrarily large and different private laws. -/
theorem binary_formula :
    commonValue Bool n.p = min (binEntropy n.p / 2) (value n) :=
  (binary_value_all n).trans (with_gate n)

theorem equality_iff : commonValue Bool n.p = value n ↔ Diagonal.crossing.p ≤ n.p := by
  rw [binary_formula,min_eq_right_iff,value,min_le_iff,or_iff_right (half_lt_self
    (entropy_pos n)).not_ge,← not_lt,← not_lt (a := n.p),gate_level]
  rw [show binEntropy n.p / 2 = 1 / 2 * binEntropy n.p by ring]
  exact not_congr (level_test n (d := 1/2) (by norm_num)).2.2

theorem binary_advantage : commonValue Bool n.p < value n ↔ n.p < Diagonal.crossing.p := by
  have h : commonValue Bool n.p ≤ value n := (binary_formula n).trans_le (min_le_right _ _)
  rw [h.lt_iff_ne,Ne,equality_iff,not_le]

/-- With independently chosen finite private laws a joint encoder
strictly improves on simultaneous messages at every interior noise. -/
theorem joint_advantage : optimum n < value n := by
  rcases lt_or_ge n.p Diagonal.crossing.p with lo|hi
  · exact (common_bounds n Bool).1.trans_lt ((binary_advantage n).mpr lo)
  rw [← (equality_iff n).mpr hi]
  refine (common_bounds n Bool).1.lt_of_ne fun e => ?_
  have a := (common_eq_iff n Bool).mp e.symm
  have b := Diagonal.after_star.trans_le hi
  simp [b.not_ge] at a

end Rati.Condensation.NoisyParity.Masks.Parallel
