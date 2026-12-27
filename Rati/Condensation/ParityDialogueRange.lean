/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialoguePhase
import Rati.Condensation.ParityParallelPeak

/-!
# The separate optimum lies strictly between the two partial rates
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

variable {n : Noise} {q r : ℝ}

theorem threshold_lt_switch : Parallel.threshold.p < switchNoise.p :=
  Parallel.bracket.2.trans ((show (Parallel.high : ℝ) < lowP by
    norm_num [Parallel.high,lowP]).trans switch_bracket.1)

theorem value_cap (n : Noise) : value n < Parallel.costHi :=
  ((beats_separate n).trans_le (Parallel.peak n).1).trans Parallel.cost_bracket.2

private theorem third_expensive {n : Noise} (up : switchNoise.p ≤ n.p) :
    (Parallel.costHi : ℝ) < Priority.left n.p (2/9) (1/3) := by
  let m : Noise := ⟨(0.09 : ℚ),by norm_num,by norm_num⟩
  have k : m.p ≤ n.p := (show m.p ≤ lowP by norm_num [m,lowP]).trans
    (switch_bracket.1.le.trans up)
  have a := (Trial.cost_estimates (n := m) (p := 0.09) rfl
    (show (2/9:ℚ) ∈ Ioo 0 1 by decide +kernel) (show (1/3:ℚ) ∈ Ioo 0 1 by decide +kernel)).1
  have b : (Parallel.costHi : ℝ) < (Trial.firstB 0.09 (2/9) (1/3)).lo :=
    Rat.cast_lt.mpr (by decide +kernel)
  have z : (Parallel.costHi : ℝ) < Priority.left m.p ((2/9:ℚ):ℝ) ((1/3:ℚ):ℝ) := b.trans_le a.1
  rw [show ((2/9:ℚ):ℝ) = 2/9 by norm_num,show ((1/3:ℚ):ℝ) = 1/3 by norm_num] at z
  exact z.trans_le (left_noise k (by norm_num) (by norm_num))

namespace Pin
variable (h : Pin n q r)
include h

theorem below_balanced : q < balanced n :=
  (balance_sign n (Ioo_subset_Icc_self h.first)).1.mp
    (sub_neg.mpr (h.residual.symm.trans_lt
      (joint_strict_right n h.first.2 h.first.2.le h.second.2.le h.ordered)))

theorem above_balanced : balanced n < r := by
  have a := (balance_sign n (Ioo_subset_Icc_self h.second)).2.2
  apply a.mp
  apply sub_pos.mpr
  have e := joint_strict_left n h.second.2 h.first.2.le h.second.2.le h.ordered
  exact (e.trans_eq h.residual).trans (h.equal.symm.trans_lt
    (discount n h.first.1 (Ioo_subset_Ioc_self h.second)))

theorem first_small : q < 2 / 9 :=
  h.below_balanced.trans_le (Parallel.width_cap (threshold_lt_switch.le.trans
    ((partial_iff n).mp ⟨_,_,h⟩)))

theorem second_small : r < 1 / 3 := by
  have p := (partial_iff n).mp ⟨_,_,h⟩
  have a := (value_cap n).trans ((third_expensive p).trans_le
    (left_anti n h.first_small.le (by norm_num)))
  rw [h.value_eq] at a
  rcases lt_trichotomy r (1/3) with l|e|g
  · exact l
  · exact (a.ne (e ▸ h.equal.symm)).elim
  have k := left_between n h.first.2.le (by norm_num) g h.second.2
  exact (k.not_ge (h.equal.trans_le (le_min a.le h.full))).elim

theorem sum_small : q + r < 1 := by linarith only [h.first_small,h.second_small]

end Pin

end Rati.Condensation.NoisyParity.Masks.Dialogue
