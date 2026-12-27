/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveCopiesSwitch
import Rati.Condensation.ParityInteractiveOneMaskPhase
import Rati.Condensation.ParityInteractivePrices
import Rati.Condensation.ParityParallelPeak

/-!
# The price of a full reply versus simultaneous messages
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

variable {n m : Noise}

/-- The first mark at the smaller of the two prices. -/
def rate (n : Noise) := min (Dialogue.fullRate n) (balanced n)

def value (n : Noise) := side n.p (rate n)

theorem rate_mem (n : Noise) : rate n ∈ Ioo (0 : ℝ) (1/2) :=
  ⟨lt_min (Dialogue.full_mem n).1 (balanced_mem n).1,
    (min_le_right _ _).trans_lt (balanced_mem n).2⟩

theorem unit (n : Noise) : rate n ∈ Icc (0 : ℝ) 1 :=
  ⟨(rate_mem n).1.le,(rate_mem n).2.le.trans (by norm_num)⟩

theorem before (h : n.p ≤ switchNoise.p) : rate n = Dialogue.fullRate n := by
  apply min_eq_left
  rcases h.eq_or_lt with e|l
  · rw [Noise.p_injective e,switch_eq]
  exact (rates_lt l).le

theorem after (h : switchNoise.p ≤ n.p) : rate n = balanced n := by
  apply min_eq_right
  rcases h.eq_or_lt with e|l
  · rw [← Noise.p_injective e,switch_eq]
  exact (rates_gt l).le

theorem early (h : n.p ≤ switchNoise.p) : value n = Dialogue.fullPrice n := by
  rw [value,before h]
  rfl

theorem threshold_lt : Parallel.threshold.p < switchNoise.p :=
  Dialogue.threshold_lt_switch.trans (OneWay.order.1.trans order.1)

theorem late (h : switchNoise.p ≤ n.p) : value n = Parallel.value n := by
  rw [value,after h,Parallel.after (threshold_lt.le.trans h)]
  rfl

theorem cheaper_full (l : n.p < switchNoise.p) : Dialogue.fullPrice n < Parallel.value n :=
  lt_min (Dialogue.full_below n)
    (side_rises n (Ioo_subset_Icc_self (Dialogue.full_mem n)) (balanced_half n) (rates_lt l))

theorem cheaper_pair (l : switchNoise.p < n.p) : Parallel.value n < Dialogue.fullPrice n :=
  (min_le_right _ _).trans_lt
    (side_rises n (balanced_half n) (Ioo_subset_Icc_self (Dialogue.full_mem n)) (rates_gt l))

theorem formula (n : Noise) : value n = min (Dialogue.fullPrice n) (Parallel.value n) := by
  rcases lt_trichotomy n.p switchNoise.p with h|e|h
  · rw [early h.le,min_eq_left (cheaper_full h).le]
  · rw [← early e.le,← late e.ge,min_self]
  rw [late h.le,min_eq_right (cheaper_pair h).le]

/-- The same price if allowed to choose between one private mask
with a reply, or both private masks with no interaction. -/
theorem choice (n : Noise) : value n = min (OneMask.value n) (Parallel.value n) := by
  rw [formula,OneMask.formula,min_assoc,min_eq_right (one_lower n)]

theorem compare (n : Noise) :
    (OneMask.value n < Parallel.value n ↔ n.p < switchNoise.p) ∧
    (OneMask.value n = Parallel.value n ↔ n = switchNoise) ∧
    (Parallel.value n < OneMask.value n ↔ switchNoise.p < n.p) := by
  rcases lt_trichotomy n.p switchNoise.p with l|e|h
  · have a := (OneMask.full (l.trans order.2).le).trans_lt (cheaper_full l)
    exact ⟨iff_of_true a l,iff_of_false a.ne (fun t => l.ne (congrArg Noise.p t)),
      iff_of_false a.not_gt l.not_gt⟩
  · rw [Noise.p_injective e,OneMask.full order.2.le,← late le_rfl,early le_rfl]
    simp
  have a : Parallel.value n < OneMask.value n := by
    rw [OneMask.formula]
    exact lt_min (cheaper_pair h) ((separate_gain n).mpr (threshold_lt.trans h))
  exact ⟨iff_of_false a.not_gt h.not_gt,iff_of_false a.ne' (fun t => h.ne' (congrArg Noise.p t)),
    iff_of_true a h⟩

theorem rises (lo : m.p ≤ switchNoise.p) (up : n.p < m.p) : value n < value m := by
  rw [early lo,early (up.le.trans lo)]
  exact Dialogue.full_price_strict up

theorem falls (hi : switchNoise.p ≤ n.p) (up : n.p < m.p) : value m < value n := by
  rw [late hi,late (hi.trans up.le)]
  exact Parallel.falls (threshold_lt.le.trans hi) up

theorem peak (n : Noise) :
    value n ≤ value switchNoise ∧ (value n = value switchNoise ↔ n = switchNoise) := by
  rcases lt_trichotomy n.p switchNoise.p with l|e|h
  · have a := rises le_rfl l
    exact ⟨a.le,iff_of_false a.ne (fun k => l.ne (congrArg Noise.p k))⟩
  · rw [Noise.p_injective e]
    simp
  have a := falls le_rfl h
  exact ⟨a.le,iff_of_false a.ne (fun k => h.ne (congrArg Noise.p k.symm))⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
