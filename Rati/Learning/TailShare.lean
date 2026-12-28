/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OrderedGain
import Rati.Learning.TradeoffStability

/-! # What does moving a threshold to the right cost?

The ratio of the two upper tail masses increases with the threshold.
This yields a lower bound for the remaining gain even in a far tail.
All bounds include atoms and permit zero weights.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g Z : Ω → ℝ} {a b : ℝ}

theorem SamplingWeight.tail (hf : SamplingWeight P f) (hz : Measurable Z) (b : ℝ) :
    1 - weightedMean P (belowScore Z b) f = massShare P f {x | b < Z x} := by
  have hm := measurableSet_le hz (measurable_const (a := b))
  have he : {x | b < Z x} = {x | Z x ≤ b}ᶜ := by ext; simp
  rw [he, massShare_compl hf.finite hf.pos hm, massShare_eq _ _ hm]
  rfl

theorem SamplingWeight.tail_le [IsFiniteMeasure P] (hf : SamplingWeight P f) (hz : Measurable Z)
    (hu : ∀ x, f x ≤ 1) (b : ℝ) :
    1 - weightedMean P (belowScore Z b) f ≤ P.real {x | b < Z x} / (∫ x, f x ∂P) := by
  rw [hf.tail hz]
  apply div_le_div_of_nonneg_right _ hf.pos.le
  refine (integral_mono hf.finite.restrict (integrable_const _) hu).trans_eq ?_
  rw [setIntegral_const, smul_eq_mul, mul_one]

theorem SamplingWeight.le_tail [IsProbabilityMeasure P] (hf : SamplingWeight P f)
    (hz : Measurable Z) (ho : ∀ x y, Z x ≤ Z y → f x ≤ f y) (b : ℝ) :
    P.real {x | b < Z x} ≤ 1 - weightedMean P (belowScore Z b) f := by
  have hu : SamplingWeight P (fun _ => 1) := ⟨fun _ => zero_le_one, integrable_const _, by simp⟩
  have hh : OrderedReports P (fun _ => 1) f Z :=
    ⟨hu, hf, hz, fun x y h => by simpa using ho x y h⟩
  refine le_trans (le_of_eq ?_) (sub_le_sub (le_refl (1 : ℝ)) (hh.cutoff b))
  rw [hu.tail hz, massShare, setIntegral_const, smul_eq_mul, mul_one]
  simp

namespace OrderedReports

variable (h : OrderedReports P f g Z)
include h

theorem tail_ratio (hab : a ≤ b) :
    (1 - weightedMean P (belowScore Z a) g) * (1 - weightedMean P (belowScore Z b) f) ≤
      (1 - weightedMean P (belowScore Z a) f) * (1 - weightedMean P (belowScore Z b) g) := by
  let A := belowScore Z a
  let B := belowScore Z b
  have ha : Retention A := Retention.below h.measurable _
  have hb : Retention B := Retention.below h.measurable _
  have hd : Retention (fun x => B x - A x) := by
    have he : ∀ x, min (B x) (A x) = A x := by
      intro x
      apply min_eq_right
      by_cases hx : Z x ≤ a
      · simp [A, B, belowScore, hx, hx.trans hab]
      simpa [A, belowScore, hx] using (hb.unit x).1
    simpa only [he] using hb.above ha
  have hh := h.separated hd hb.compl (by
    intro x y hx hy
    have hx' : Z x ≤ b := by_contra fun hn =>
      hx (by simp [A, B, belowScore, hn, show ¬ Z x ≤ a from fun he => hn (he.trans hab)])
    have hy' : b < Z y := lt_of_not_ge fun hn => hy (by simp [B, belowScore, hn])
    exact hx'.trans hy'.le)
  rw [h.first.share_sub hb ha, h.second.share_sub hb ha, h.first.compl hb, h.second.compl hb] at hh
  unfold A B at hh
  linarith only [hh]

theorem later_gain (hab : a ≤ b) :
    (weightedMean P (belowScore Z a) f - weightedMean P (belowScore Z a) g) *
      (1 - weightedMean P (belowScore Z b) f) ≤
    weightedMean P (belowScore Z b) f - weightedMean P (belowScore Z b) g := by
  have hh := h.tail_ratio hab
  have hn := mul_nonneg (h.first.mem (Retention.below h.measurable a)).1
    (sub_nonneg.mpr (h.cutoff b))
  linarith only [hh, hn]

end OrderedReports
end Rati.Learning
