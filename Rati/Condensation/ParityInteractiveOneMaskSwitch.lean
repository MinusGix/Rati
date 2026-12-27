/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneSwitch
import Rati.Condensation.ParityDialogueBracket
import Rati.Condensation.ParityDialogueContinuity
import Rati.Condensation.ParityParallelAtomBounds

/-!
# When the first mark is the same with and without a full reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
open Real Set Priority Priority.Diagonal Parallel TwoReader

open Rati.Condensation.Bracket

variable {n : Noise}

def lowP : ℚ := 0.108884312081055000
def highP : ℚ := 0.108884312081055005
private def x : ℚ := 0.222355682243400155

private def lo : Noise := ⟨lowP,by norm_num [lowP],by norm_num [lowP]⟩
private def hi : Noise := ⟨highP,by norm_num [highP],by norm_num [highP]⟩

/-- A single rational probe separates the two roots in opposite
directions at the ends of the bracket. -/
private theorem sample :
    Dialogue.fullRate lo < (x : ℝ) ∧ (x : ℝ) < OneWay.mark lo ∧
    OneWay.mark hi < (x : ℝ) ∧ (x : ℝ) < Dialogue.fullRate hi := by
  have a : x ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have k := Trial.unit a
  have i : lo.p = lowP := rfl
  have j : hi.p = highP := rfl
  have l : Priority.left lo.p x 1 < side lo.p x :=
    (Dialogue.full_estimate i a).lt (Trial.cost_estimates i a a).2.1 (by decide +kernel)
  have h : side hi.p x < Priority.left hi.p x 1 :=
    (Trial.cost_estimates j a a).2.1.lt (Dialogue.full_estimate j a) (by decide +kernel)
  have s := binary_spec (show x/2 ∈ Ioo (0:ℚ) 1 by decide +kernel)
  refine ⟨(Dialogue.full_sign lo k).2.mp l,(OneWay.mark_compare lo k).1.mpr ?_,
    (OneWay.mark_compare hi k).2.mpr ?_,(Dialogue.full_sign hi k).1.mp h⟩
  · rw [i]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using
      (s.add (binary_spec (Trial.noise_mem i))).lt Trial.two (by decide +kernel)
  · rw [j]
    simpa only [Rat.cast_div,Rat.cast_ofNat] using
      Trial.two.lt (s.add (binary_spec (Trial.noise_mem j))) (by decide +kernel)

theorem exists_switch :
    ∃ n : Noise, n.p ∈ Ioo (lowP : ℝ) highP ∧ Dialogue.fullRate n = OneWay.mark n := by
  obtain ⟨l,k,e,h⟩ := sample
  have up : lo.p < hi.p := Rat.cast_lt.mpr (by decide +kernel : lowP < highP)
  apply Noise.meet Dialogue.fullRate OneWay.mark up (l.trans k) (e.trans h)
  intro P _ f hf _
  exact ⟨Dialogue.continuous_fullRate f hf,OneWay.continuous_mark f hf⟩

def switchNoise := exists_switch.choose

theorem bracket : switchNoise.p ∈ Ioo (lowP : ℝ) highP := exists_switch.choose_spec.1

theorem switch_eq : Dialogue.fullRate switchNoise = OneWay.mark switchNoise :=
  exists_switch.choose_spec.2

theorem order : OneWay.switchNoise.p < switchNoise.p ∧ switchNoise.p < pivot.p :=
  ⟨OneWay.bracket.2.trans (lt_trans (by norm_num [OneWay.highP,lowP]) bracket.1),
    bracket.2.trans (lt_trans (by norm_num [highP,pivotLo]) pivot_bracket.1)⟩

theorem rates_lt (l : n.p < switchNoise.p) : Dialogue.fullRate n < OneWay.mark n :=
  (Dialogue.full_rate_strict l).trans ((switch_eq).trans_lt (OneWay.mark_strict l))

theorem rates_gt (h : switchNoise.p < n.p) : OneWay.mark n < Dialogue.fullRate n :=
  (OneWay.mark_strict h).trans (switch_eq.symm.trans_lt (Dialogue.full_rate_strict h))

theorem unique_switch (e : Dialogue.fullRate n = OneWay.mark n) : n = switchNoise := by
  rcases lt_trichotomy n.p switchNoise.p with l|k|h
  · exact False.elim ((rates_lt l).ne e)
  · exact Noise.p_injective k
  exact False.elim ((rates_gt h).ne e.symm)

end Rati.Condensation.NoisyParity.Masks.Interactive.OneMask
