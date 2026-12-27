/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityInteractiveOneMaskSwitch
import Rati.Condensation.ParitySymmetricMotion

/-!
# Where a full reply meets two simultaneous marks
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive.Copies
open Real Set Priority Priority.Diagonal TwoReader

open Rati.Condensation.Bracket

variable {n : Noise}

def lowP : ℚ := 0.099088836897359515
def highP : ℚ := 0.099088836897359519
private def x : ℚ := 0.206097145620037691

private def lo : Noise := ⟨lowP,by norm_num [lowP],by norm_num [lowP]⟩
private def hi : Noise := ⟨highP,by norm_num [highP],by norm_num [highP]⟩

/-- At the lower endpoint the order is full reply, side, joint.
The upper endpoint reverses all three costs. -/
private theorem sample :
    Dialogue.fullRate lo < (x : ℝ) ∧ (x : ℝ) < balanced lo ∧
    balanced hi < (x : ℝ) ∧ (x : ℝ) < Dialogue.fullRate hi := by
  have a : x ∈ Ioo (0 : ℚ) 1 := by decide +kernel
  have k := Trial.unit a
  have i : lo.p = lowP := rfl
  have j : hi.p = highP := rfl
  obtain ⟨_,s,t,_⟩ := Trial.cost_estimates i a a
  obtain ⟨_,u,v,_⟩ := Trial.cost_estimates j a a
  exact ⟨(Dialogue.full_sign lo k).2.mp ((Dialogue.full_estimate i a).lt s (by decide +kernel)),
    (balance_sign lo k).1.mp (sub_neg.mpr (s.lt t (by decide +kernel))),
    (balance_sign hi k).2.2.mp (sub_pos.mpr (v.lt u (by decide +kernel))),
    (Dialogue.full_sign hi k).1.mp (u.lt (Dialogue.full_estimate j a) (by decide +kernel))⟩

theorem exists_switch :
    ∃ n : Noise, n.p ∈ Ioo (lowP : ℝ) highP ∧ Dialogue.fullRate n = balanced n := by
  obtain ⟨l,k,e,h⟩ := sample
  have up : lo.p < hi.p := Rat.cast_lt.mpr (by decide +kernel : lowP < highP)
  apply Noise.meet Dialogue.fullRate balanced up (l.trans k) (e.trans h)
  intro P _ f hf _
  exact ⟨Dialogue.continuous_fullRate f hf,continuous_balanced f hf⟩

def switchNoise := exists_switch.choose

theorem bracket : switchNoise.p ∈ Ioo (lowP : ℝ) highP := exists_switch.choose_spec.1

theorem switch_eq : Dialogue.fullRate switchNoise = balanced switchNoise :=
  exists_switch.choose_spec.2

theorem order : OneWay.switchNoise.p < switchNoise.p ∧ switchNoise.p < OneMask.switchNoise.p :=
  ⟨OneWay.bracket.2.trans (lt_trans (by norm_num [OneWay.highP,lowP]) bracket.1),
    bracket.2.trans (lt_trans (by norm_num [highP,OneMask.lowP]) OneMask.bracket.1)⟩

theorem rates_lt (l : n.p < switchNoise.p) : Dialogue.fullRate n < balanced n :=
  (Dialogue.full_rate_strict l).trans (switch_eq.trans_lt (balanced_strict n l))

theorem rates_gt (h : switchNoise.p < n.p) : balanced n < Dialogue.fullRate n :=
  (balanced_strict switchNoise h).trans (switch_eq.symm.trans_lt (Dialogue.full_rate_strict h))

theorem unique_switch (e : Dialogue.fullRate n = balanced n) : n = switchNoise := by
  rcases lt_trichotomy n.p switchNoise.p with l|k|h
  · exact False.elim ((rates_lt l).ne e)
  · exact Noise.p_injective k
  exact False.elim ((rates_gt h).ne e.symm)

end Rati.Condensation.NoisyParity.Masks.Interactive.Copies
