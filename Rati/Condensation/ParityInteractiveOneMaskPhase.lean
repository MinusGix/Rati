/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneMaskValue
import Rati.Condensation.ParityInteractiveOnePeak
import Rati.Condensation.ParityDialoguePhase

/-!
# The one-mask peak and two thresholds for public communication
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

variable {n m : Noise} {q r : ℝ}

theorem rises (lo : m.p ≤ switchNoise.p) (up : n.p < m.p) : value n < value m := by
  rw [full lo,full (up.le.trans lo)]
  exact Dialogue.full_price_strict up

theorem falls (hi : switchNoise.p ≤ n.p) (up : n.p < m.p) : value m < value n := by
  rw [single hi,single (hi.trans up.le)]
  exact (OneWay.drop (order.1.le.trans hi) up).trans_lt (sub_lt_self _
    (div_pos (sub_pos.mpr (flip_lt up)) (by norm_num)))

theorem peak (n : Noise) :
    value n ≤ value switchNoise ∧ (value n = value switchNoise ↔ n = switchNoise) := by
  rcases lt_trichotomy n.p switchNoise.p with l|e|h
  · have a := rises le_rfl l
    exact ⟨a.le,iff_of_false a.ne (fun k => l.ne (congrArg Noise.p k))⟩
  · rw [Noise.p_injective e]
    simp
  have a := falls le_rfl h
  exact ⟨a.le,iff_of_false a.ne (fun k => h.ne (congrArg Noise.p k.symm))⟩

/-- A second private law helps exactly above the reply switch,
even with an unlimited number of public messages. -/
theorem needs_both (n : Noise) : Dialogue.value n < value n ↔ Dialogue.switchNoise.p < n.p := by
  rw [formula,lt_min_iff]
  have lt := (Dialogue.beats_separate n).trans_le (Interactive.one_lower n)
  rw [and_iff_left lt,(Dialogue.full_cap n).lt_iff_ne,Ne,Dialogue.full_iff,not_le]

/-- A single active mask gains from a reply up to the later switch. -/
theorem helps (n : Noise) : value n < Interactive.price n 1 ↔ n.p < switchNoise.p := by
  refine ⟨fun h => lt_of_not_ge fun k => h.ne (single k),fun l => ?_⟩
  exact (full l.le).trans_lt (reply_gain l)

/-- The reduced mark width is forced. The second rate here refers
only to the branch after a miss. -/
theorem optimal_rates (k : q ∈ Icc (0 : ℝ) 1) (a : r = 0 ∨ r = 1)
    (h : maxExcess (Dialogue.prices n q r) ≤ value n) :
    q = width n ∧ ((n.p ≤ switchNoise.p ∧ r = 1) ∨ (switchNoise.p ≤ n.p ∧ r = 0)) := by
  rcases a with rfl|rfl
  · rw [stop_cost k] at h
    have hi : switchNoise.p ≤ n.p :=
      le_of_not_gt fun l => ((helps n).mpr l).not_ge ((OneWay.upper n k).trans h)
    rw [single hi] at h
    rcases (OneWay.rates k).mp (h.antisymm (OneWay.upper n k)) with b|b
    · exact False.elim ((order.1.trans_le hi).not_ge b.1)
    exact ⟨b.2.trans (after hi).symm,.inr ⟨hi,rfl⟩⟩
  have lo : n.p ≤ switchNoise.p := by
    by_contra! hi
    rw [single hi.le] at h
    exact (stop_gain hi).not_ge ((full_lower n k).trans h)
  rw [full lo] at h
  exact ⟨(Dialogue.full_necessary n k h).trans (before lo).symm,.inl ⟨lo,rfl⟩⟩

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
