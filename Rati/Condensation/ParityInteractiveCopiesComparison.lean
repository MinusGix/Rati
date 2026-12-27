/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesMinimum
import Rati.Condensation.ParityDialogueJoint

/-!
# What changes when one resource at a time is released
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable (n : Noise)

/-- The gain from separate biases appears exactly when the optimal
conversation stops requiring a whole bit in reply. -/
theorem different_laws : Dialogue.value n < value n ↔ Dialogue.switchNoise.p < n.p := by
  rw [formula,lt_min_iff,and_iff_left (Dialogue.beats_separate n),
    (Dialogue.full_cap n).lt_iff_ne,Ne,Dialogue.full_iff,not_le]

theorem free_le : Dialogue.value n ≤ value n :=
  (le_min (Dialogue.full_cap n) (Dialogue.beats_separate n).le).trans_eq (formula n).symm

/-- The gate is the same extra option in both columns, even when
the public encoder is also required to use identical binary laws. -/
theorem with_gate : commonValue Bool n.p = min (binEntropy n.p / 2) (value n) := by
  rw [Parallel.binary_formula,formula,← min_assoc,min_eq_left (Dialogue.gate_lt n).le]

theorem gate_gain : commonValue Bool n.p < value n ↔ n.p < crossing.p := by
  have h : commonValue Bool n.p < Dialogue.fullPrice n :=
    ((Parallel.binary_formula n).trans_le (min_le_left _ _)).trans_lt (Dialogue.gate_lt n)
  rw [formula,lt_min_iff,and_iff_right h,Parallel.binary_advantage]

theorem versus_separate : value n < Parallel.value n ↔ n.p < switchNoise.p := by
  rw [choice,min_lt_iff,lt_self_iff_false,or_false,(compare n).1]

theorem versus_one : value n < OneMask.value n ↔ switchNoise.p < n.p := by
  rw [choice,min_lt_iff,lt_self_iff_false,false_or,(compare n).2.2]

/-- Giving up either public computation or matching biases already
attains the unrestricted price. The better relaxation changes at the
joint switch. -/
theorem joint_choice : optimum n = min (commonValue Bool n.p) (Dialogue.value n) := by
  rw [with_gate,min_assoc,min_eq_right (free_le n)]
  exact congrArg Prod.snd (Dialogue.gate_pair n)

theorem versus_joint :
    (commonValue Bool n.p < Dialogue.value n ↔ n.p < star.p) ∧
    (commonValue Bool n.p = Dialogue.value n ↔ n.p = star.p) ∧
    (Dialogue.value n < commonValue Bool n.p ↔ star.p < n.p) := by
  have a := Dialogue.joint_strict n
  rw [joint_choice,min_lt_iff,lt_self_iff_false,or_false] at a
  have b := Dialogue.versus_binary n
  refine ⟨a,?_,b⟩
  rw [eq_iff_le_not_lt,eq_iff_le_not_lt (a := n.p),← not_lt,b,a,not_lt]

/-- Two exact windows. In the first, either extra resource strictly
helps. In the second, even the costlier of the two restrictions
improves strictly on a single message. -/
theorem windows :
    (max (commonValue Bool n.p) (Dialogue.value n) < value n ↔
      n.p ∈ Ioo Dialogue.switchNoise.p crossing.p) ∧
    (max (OneMask.value n) (Parallel.value n) < price n 1 ↔
      n.p ∈ Ioo Parallel.threshold.p OneMask.switchNoise.p) := by
  simp only [max_lt_iff,gate_gain,different_laws,OneMask.helps,separate_gain,mem_Ioo]
  exact ⟨and_comm,and_comm⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
