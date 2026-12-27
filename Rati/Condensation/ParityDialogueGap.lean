/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueShort

/-!
# The signed test for a partial reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

variable (n : Noise)

/-- Compare the full reply budget to what remains jointly after
the cheapest rate that spends that budget on the reply. -/
def gap := fullPrice n - joint n.p (fullRate n) (short n)

theorem gap_strict {n m : Noise} (low : n.p ≤ 1 / 10) (up : n.p < m.p) :
    gap n < gap m := by
  have a := Ioo_subset_Icc_self (short_small n low)
  obtain ⟨z,hz,p,k⟩ := carry_reply up a (short_eq n).le
  have b := short_bound m (hz.2.trans_lt (a.2.trans_lt (by norm_num))) p.le
  have e := (joint_anti m le_rfl (full_unit m).2.le b (short_mem m).2).trans k
  unfold gap
  linarith only [full_price_strict up,e]

theorem tie_of_zero (p : n.p ≤ 1 / 10) (h : gap n = 0) :
    Pin n (fullRate n) (short n) :=
  ⟨full_unit n,⟨(short_mem n).1,(short_small n p).2.trans (by norm_num)⟩,
    short_eq n,(sub_eq_zero.mp h).symm,(full_eq n).le⟩

theorem improves_of_pos (p : n.p ≤ 1 / 10) (h : 0 < gap n) :
    value n < fullPrice n :=
  slack_joint n (full_unit n) ⟨(short_mem n).1,(short_small n p).2.trans (by norm_num)⟩
    (full_below n) (full_eq n).le le_rfl (short_eq n).le (sub_pos.mp h)

variable {n} {q r : ℝ}

theorem Pin.short_bound (h : Pin n q r) : r ≤ short n :=
  Dialogue.short_bound n h.second.2
    (((left_anti n h.bound (Ioo_subset_Icc_self h.second)).trans_eq h.equal).trans
      (h.value_eq.ge.trans (full_cap n)))

/-- The residual at the short reply is no larger than at any pin.
In particular a negative gap rules out every partial optimum. -/
theorem Pin.gap_bound (h : Pin n q r) : fullPrice n - value n ≤ gap n :=
  sub_le_sub_left ((joint_anti n h.bound (full_unit n).2.le h.short_bound (short_mem n).2).trans_eq
    (h.residual.trans h.value_eq.symm)) _

theorem Pin.gap_nonneg (h : Pin n q r) : 0 ≤ gap n :=
  (sub_nonneg.mpr (full_cap n)).trans h.gap_bound

theorem gap_pos_of_strict (h : value n < fullPrice n) : 0 < gap n := by
  obtain ⟨_,_,k⟩ := pin_of_strict n h
  exact (sub_pos.mpr h).trans_le k.gap_bound

theorem full_of_gap (h : gap n ≤ 0) : value n = fullPrice n :=
  (full_cap n).eq_or_lt.resolve_right (fun lt => h.not_gt (gap_pos_of_strict lt))

end Rati.Condensation.NoisyParity.Masks.Dialogue
