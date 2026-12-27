/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueScalar
import Rati.Condensation.ParityParallelComparison

/-!
# Comparing four communication and mask restrictions
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority

variable (n : Noise) {t : ℝ}

theorem switch_lt_star : switchNoise.p < star.p :=
  switch_small.trans_lt ((show (1 : ℝ)/10 < 0.15 by norm_num).trans_le star_ge)

/-- Adding the gate to the two communication models gives exactly
the corresponding joint-encoder values. -/
theorem gate_pair :
    (commonValue Bool n.p, optimum n) =
      (min (binEntropy n.p / 2) (Parallel.value n), min (binEntropy n.p / 2) (value n)) :=
  Prod.ext (Parallel.binary_formula n) ((optimum_eq_pinScore n).trans (gate_formula n))

theorem joint_root (h : t ∈ allowances n) :
    balance n (binEntropy n.p / 2) t = 0 ↔ t = optimum n :=
  (gate_root n h).trans (by rw [optimum_eq_pinScore])

/-- The value of a reply equals the unrestricted price precisely
from the original gate transition onwards. -/
theorem joint_iff : value n = optimum n ↔ star.p ≤ n.p := by
  rw [optimum_eq_pinScore]
  refine ⟨fun e => le_of_not_gt fun l => (gate_strict n l).ne ?_,after_star n⟩
  exact (pinScore_before n l.le).symm.trans e.symm

theorem joint_strict : optimum n < value n ↔ n.p < star.p := by
  have h : optimum n ≤ value n := (congrArg Prod.snd (gate_pair n)).trans_le (min_le_right _ _)
  rw [h.lt_iff_ne,ne_comm,Ne,joint_iff,not_le]

theorem Pin.joint_rates {n : Noise} {q r : ℝ} (h : Pin n q r) (hi : star.p ≤ n.p) :
    q = firstMark n (pinScore n) ∧ r = secondMark n (pinScore n) := by
  have k : value n < fullPrice n := after (switch_lt_star.trans_le hi)
  rw [← after_star n hi,← early_below n (positive n).le k,h.early_eq,h.first_eq]
  exact ⟨rfl,rfl⟩

/-- Above the gate transition a reply with freely chosen independent
masks even beats joint encoding with an identical binary law. -/
theorem versus_binary : value n < commonValue Bool n.p ↔ star.p < n.p := by
  rw [Parallel.binary_formula,lt_min_iff,and_iff_left (beats_separate n)]
  rcases lt_or_ge n.p star.p with lo|hi
  · exact iff_of_false (gate_strict n lo).not_gt lo.not_gt
  rw [after_star n hi]
  rcases hi.eq_or_lt with e|g
  · exact iff_of_false (pinScore_before n e.ge).not_lt e.not_lt
  exact iff_of_true (((pinScore_pinned n hi).improves g).trans_le (min_le_left _ _)) g

end Rati.Condensation.NoisyParity.Masks.Dialogue
