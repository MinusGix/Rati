/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueBracket
import Rati.Condensation.ParityDialogueContinuity
import Rati.Condensation.ParityNoiseInterval

/-!
# The unique switch from a full to a partial reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

/-- The crossing lies in an interval of width four times ten to
the minus eighteen. Only the two endpoint signs use computation. -/
theorem exists_switch : ∃ n : Noise, n.p ∈ Ioo (lowP : ℝ) highP ∧ gap n = 0 := by
  let a : Noise := ⟨lowP,by norm_num [lowP],by norm_num [lowP]⟩
  let b : Noise := ⟨highP,by norm_num [highP],by norm_num [highP]⟩
  have hl : a.p < b.p := Rat.cast_lt.mpr (by decide +kernel : lowP < highP)
  apply Noise.meet gap (fun _ => 0) hl (low_test rfl) (high_test rfl)
  intro P _ f hf h
  have bound : b.p ≤ 1/10 := by norm_num [b,highP]
  exact ⟨continuous_gap f hf (fun p => (h p).2.trans bound),continuous_const⟩

def switchNoise := exists_switch.choose

theorem switch_bracket : switchNoise.p ∈ Ioo (lowP : ℝ) highP := exists_switch.choose_spec.1

theorem switch_zero : gap switchNoise = 0 := exists_switch.choose_spec.2

theorem switch_small : switchNoise.p ≤ 1 / 10 :=
  switch_bracket.2.le.trans (by norm_num [highP])

theorem switch_pin : Pin switchNoise (fullRate switchNoise) (short switchNoise) :=
  tie_of_zero switchNoise switch_small switch_zero

variable {n : Noise}

theorem before (low : n.p < switchNoise.p) : gap n < 0 :=
  (gap_strict (low.le.trans switch_small) low).trans_eq switch_zero

theorem after (high : switchNoise.p < n.p) : value n < fullPrice n :=
  carry_improves high (Ioo_subset_Icc_self (short_small _ switch_small))
    (short_eq _).le switch_pin.residual.le

theorem gap_sign (n : Noise) :
    (gap n < 0 ↔ n.p < switchNoise.p) ∧
    (gap n = 0 ↔ n = switchNoise) ∧
    (0 < gap n ↔ switchNoise.p < n.p) := by
  rcases lt_trichotomy n.p switchNoise.p with l|e|g
  · have a := before l
    have k : n ≠ switchNoise := fun h => l.ne (congrArg Noise.p h)
    simp [a,l,k,a.ne,l.not_gt,a.not_gt]
  · simp [Noise.p_injective e,switch_zero]
  have a := gap_pos_of_strict (after g)
  have k : n ≠ switchNoise := fun h => g.ne (congrArg Noise.p h.symm)
  simp [a,g,k,a.ne',g.not_gt,a.not_gt]

theorem switch_unique : ∃! n : Noise, gap n = 0 :=
  ⟨_,switch_zero,fun n => (gap_sign n).2.1.mp⟩

end Rati.Condensation.NoisyParity.Masks.Dialogue
