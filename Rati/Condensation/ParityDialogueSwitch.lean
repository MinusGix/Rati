/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityDialogueBracket
import Rati.Condensation.ParityDialogueContinuity

/-!
# The unique switch from a full to a partial reply
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Dialogue
open Real Set Priority Priority.Diagonal TwoReader

/-- The crossing lies in an interval of width four times ten to
the minus eighteen. Only the two endpoint signs use computation. -/
theorem exists_switch : ∃ n : Noise, n.p ∈ Ioo (lowP : ℝ) highP ∧ gap n = 0 := by
  let K := Icc (lowP : ℝ) highP
  have h : (lowP : ℝ) ≤ highP := by norm_num [lowP,highP]
  have a : 0 < (lowP : ℝ) := by norm_num [lowP]
  have b : (highP : ℝ) ≤ 1 / 10 := by norm_num [highP]
  let f : K → Noise := fun p => ⟨p,a.trans_le p.2.1,
    (p.2.2.trans b).trans_lt (by norm_num)⟩
  let u : K := ⟨_,left_mem_Icc.mpr h⟩
  let v : K := ⟨_,right_mem_Icc.mpr h⟩
  have c := continuous_gap f continuous_subtype_val (fun p => p.2.2.trans b)
  have l : gap (f u) < 0 := low_test rfl
  have r : 0 < gap (f v) := high_test rfl
  have : PreconnectedSpace K := isPreconnected_iff_preconnectedSpace.mp isPreconnected_Icc
  obtain ⟨p,_,e⟩ := isPreconnected_univ.intermediate_value (mem_univ u) (mem_univ v)
    c.continuousOn (show (0 : ℝ) ∈ Icc _ _ from ⟨l.le,r.le⟩)
  exact ⟨f p,⟨p.2.1.lt_of_ne fun k => (low_test (n := f p) k.symm).ne e,
    p.2.2.lt_of_ne fun k => (high_test (n := f p) k).ne e.symm⟩,e⟩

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
