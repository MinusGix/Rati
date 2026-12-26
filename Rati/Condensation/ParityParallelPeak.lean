/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityParallelBracket
import Rati.Condensation.ParitySymmetricDrop

/-!
# Hardest noise for separate messages and discounted disclosure
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Parallel
open Real Set Priority Priority.Diagonal

variable {n m : Noise} {d : ℝ}

theorem width_cap (hi : threshold.p ≤ n.p) : balanced n ≤ 2 / 9 := by
  have h : balanced threshold ≤ 2 / 9 :=
    mark_bracket.2.le.trans (by norm_num [markHi])
  have anti {x y : Noise} (le : x.p ≤ y.p) : balanced y ≤ balanced x := by
    rcases le.eq_or_lt with e|u
    · cases x; cases y; cases e; exact le_rfl
    exact (balanced_strict x u).le
  exact (anti hi).trans h

/-- Above the separate-message crossing even the absolute cost falls.
The estimate is uniform in the noise pair. -/
theorem drop (hi : threshold.p ≤ n.p) (up : n.p < m.p) :
    value m ≤ value n - (binEntropy m.p - binEntropy n.p) / 153 := by
  rw [after hi,after (hi.trans up.le)]
  exact balanced_drop (width_cap hi) up

theorem falls (hi : threshold.p ≤ n.p) (up : n.p < m.p) : value m < value n := by
  rw [after hi,after (hi.trans up.le)]
  exact balanced_falls (width_cap hi) up

theorem rises (lo : m.p ≤ threshold.p) (up : n.p < m.p) : value n < value m := by
  rw [before lo,before (up.le.trans lo)]
  exact binEntropy_strictMonoOn ⟨n.pos.le,by linarith only [n.small]⟩
    ⟨m.pos.le,by linarith only [m.small]⟩ up

/-- A disclosure cost of any positive fraction of a full bit gives
a unique hardest noise. Separate messages take the fraction one.
The common binary model with a joint encoder takes one half. -/
theorem level_peak (n : Noise) (hd : 0 < d) (cap : d ≤ 1) :
    let k := level d hd
    let z := min (d * binEntropy n.p) (balancedCost n)
    z ≤ balancedCost k ∧ (z = balancedCost k ↔ n.p = k.p) := by
  intro k z
  have same : balancedCost k = d * binEntropy k.p := (level_test k hd).2.1.mpr rfl
  have hi : threshold.p ≤ k.p :=
    le_of_not_gt fun h => cap.not_gt ((level_order hd one_pos).mp h)
  rcases lt_trichotomy n.p k.p with l|e|h
  · have a := binEntropy_strictMonoOn ⟨n.pos.le,by linarith only [n.small]⟩
      ⟨k.pos.le,by linarith only [k.small]⟩ l
    have w : z < balancedCost k :=
      ((min_le_left _ _).trans_lt (mul_lt_mul_of_pos_left a hd)).trans_eq same.symm
    exact ⟨w.le,iff_of_false w.ne l.ne⟩
  · have w : z = balancedCost k := by
      rw [show z = _ from min_eq_left (le_of_not_gt
        fun a => ((level_test n hd).1.mp a).ne' e),e,same]
    exact ⟨w.le,iff_of_true w e⟩
  have w : z < balancedCost k :=
    (min_le_right _ _).trans_lt (balanced_falls (width_cap hi) h)
  exact ⟨w.le,iff_of_false w.ne h.ne'⟩

theorem peak (n : Noise) :
    value n ≤ value threshold ∧ (value n = value threshold ↔ n.p = threshold.p) := by
  rw [after le_rfl]
  simpa only [one_mul,threshold,value] using level_peak n one_pos le_rfl

end Rati.Condensation.NoisyParity.Masks.Parallel
