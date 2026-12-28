/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OrderedReports

/-! # Attaining an exact weighted share at a finite score quantile

Only the range of the score needs to be finite. The record space
and the other information available to a rule may be arbitrary.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set

variable {Ω : Type*} {Z : Ω → ℝ} {a b t : ℝ}

/-- Retain below b, randomize with probability t at b and discard above b. -/
def scoreCut (Z : Ω → ℝ) (b t : ℝ) (ω : Ω) :=
  (1 - t) * {x | Z x < b}.indicator (fun _ => (1 : ℝ)) ω + t * belowScore Z b ω

theorem scoreCut_low {ω : Ω} (h : Z ω < b) (t : ℝ) : scoreCut Z b t ω = 1 := by
  simp [scoreCut, belowScore, h, h.le]

theorem scoreCut_tie {ω : Ω} (h : Z ω = b) (t : ℝ) : scoreCut Z b t ω = t := by
  simp [scoreCut, belowScore, h]

theorem scoreCut_high {ω : Ω} (h : b < Z ω) (t : ℝ) : scoreCut Z b t ω = 0 := by
  simp [scoreCut, belowScore, h.not_ge, h.not_gt]

variable [MeasurableSpace Ω] {P : Measure Ω} {f : Ω → ℝ}

theorem Retention.cut (hz : Measurable Z) (b : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
    Retention (scoreCut Z b t) := by
  refine ⟨(measurable_const.mul (event
    (measurableSet_lt hz (measurable_const (a := b)))).measurable).add
    (measurable_const.mul (below hz b).measurable), fun ω => ?_⟩
  rcases lt_trichotomy (Z ω) b with hl | he | hg
  · simp [scoreCut_low hl]
  · rwa [scoreCut_tie he]
  simp [scoreCut_high hg]

namespace SamplingWeight

variable (h : SamplingWeight P f)
include h

theorem cut_mean (hz : Measurable Z) (b t : ℝ) :
    weightedMean P (scoreCut Z b t) f = (1 - t) * massShare P f {x | Z x < b} +
      t * massShare P f {x | Z x ≤ b} := by
  have h₁ := measurableSet_lt hz (measurable_const (a := b))
  have h₂ := measurableSet_le hz (measurable_const (a := b))
  rw [massShare_eq _ _ h₁, massShare_eq _ _ h₂]
  simp only [weightedMean, scoreCut, add_mul, mul_assoc]
  rw [integral_add ((h.mul (Retention.event h₁)).const_mul _)
    ((h.mul (Retention.below hz _)).const_mul _), integral_const_mul, integral_const_mul]
  unfold belowScore
  ring

theorem quantile [Nonempty Ω] (hz : (range Z).Finite) (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ ω : Ω, massShare P f {x | Z x < Z ω} ≤ a ∧ a ≤ massShare P f {x | Z x ≤ Z ω} := by
  let A := {b ∈ range Z | a ≤ massShare P f {x | Z x ≤ b}}
  have hn : A.Nonempty := by
    obtain ⟨c, hc, hm⟩ := hz.isCompact.exists_isMaxOn (range_nonempty Z) continuousOn_id
    have he : {x | Z x ≤ c} = univ := eq_univ_of_forall fun x => hm (mem_range_self x)
    refine ⟨c, hc, ?_⟩
    rw [he, massShare, setIntegral_univ, div_self h.pos.ne']
    exact ha.2
  obtain ⟨c, ⟨⟨ω, rfl⟩, hc⟩, hm⟩ :=
    (hz.subset (show A ⊆ range Z from fun _ h => h.1)).isCompact.exists_isMinOn hn
      continuousOn_id
  refine ⟨ω, ?_, hc⟩
  let B := {b ∈ range Z | b < Z ω}
  by_cases hb : B.Nonempty
  · obtain ⟨d, hd, hh⟩ :=
      (hz.subset (show B ⊆ range Z from fun _ h => h.1)).isCompact.exists_isMaxOn hb
        continuousOn_id
    have he : {x | Z x < Z ω} = {x | Z x ≤ d} :=
      Set.ext fun x => ⟨fun hx => hh ⟨mem_range_self x, hx⟩, fun hx => lt_of_le_of_lt hx hd.2⟩
    rw [he]
    exact le_of_not_gt fun h' => hd.2.not_ge (hm ⟨hd.1, h'.le⟩)
  have he : {x | Z x < Z ω} = ∅ :=
    eq_empty_of_forall_notMem fun x hx => hb ⟨Z x, mem_range_self x, hx⟩
  simpa [he, massShare] using ha.1

theorem exists_cut [Nonempty Ω] (hz : Measurable Z) (hf : (range Z).Finite)
    (ha : a ∈ Icc (0 : ℝ) 1) :
    ∃ (ω : Ω) (t : ℝ), t ∈ Icc (0 : ℝ) 1 ∧ weightedMean P (scoreCut Z (Z ω) t) f = a := by
  obtain ⟨ω, hl, hu⟩ := h.quantile hf ha
  let l := massShare P f {x | Z x < Z ω}
  let u := massShare P f {x | Z x ≤ Z ω}
  rcases (hl.trans hu).eq_or_lt with he | he
  · exact ⟨ω, 0, by simp, by rw [h.cut_mean hz]; simpa using hl.antisymm (hu.trans_eq he.symm)⟩
  have hp : 0 < u - l := sub_pos.mpr he
  refine ⟨ω, (a - l) / (u - l),
    ⟨div_nonneg (sub_nonneg.mpr hl) hp.le, (div_le_one hp).mpr (sub_le_sub hu le_rfl)⟩, ?_⟩
  rw [h.cut_mean hz]
  change (1 - (a - l) / (u - l)) * l + (a - l) / (u - l) * u = a
  field_simp
  ring

end SamplingWeight
end Rati.Learning
