/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ReportTV

/-! # Signed changes of sampling weight

A change of the form g = a f + b v has a simple effect on every
retention rule. The auxiliary report v and both coefficients may
be signed. When v is a sampling weight, total variation scales by
the absolute value of its normalized coefficient.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g Z U : Ω → ℝ} {a b t : ℝ}
variable {v : Ω → ℝ}

namespace SamplingWeight

variable (hf : SamplingWeight P f) (hg : SamplingWeight P g)
include hf

theorem weightedMean_cancel (U : Ω → ℝ) :
    weightedMean P U f * (∫ x, f x ∂P) = ∫ x, U x * f x ∂P :=
  div_mul_cancel₀ _ hf.pos.ne'

include hg

theorem signed_change (hv : Integrable v P) (he : ∀ x, g x = a * f x + b * v x)
    (hu : Retention U) :
    weightedMean P U g - weightedMean P U f =
      b / (∫ x, g x ∂P) * ((∫ x, U x * v x ∂P) - weightedMean P U f * (∫ x, v x ∂P)) := by
  have hi := hv.bdd_mul hu.measurable.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hu.unit x).1).trans_le (hu.unit x).2)
  have hh : (∫ x, g x ∂P) = a * (∫ x, f x ∂P) + b * (∫ x, v x ∂P) := by
    simp_rw [he]
    rw [integral_add (hf.finite.const_mul _) (hv.const_mul _), integral_const_mul,
      integral_const_mul]
  have hj : (∫ x, U x * g x ∂P) =
      a * (∫ x, U x * f x ∂P) + b * (∫ x, U x * v x ∂P) := by
    simp only [he, mul_add, mul_left_comm (U _) a, mul_left_comm (U _) b]
    rw [integral_add ((hf.mul hu).const_mul _) (hi.const_mul _), integral_const_mul,
      integral_const_mul]
  rw [← mul_right_cancel_iff_of_pos hg.pos, sub_mul, hg.weightedMean_cancel,
    mul_right_comm (b / _), div_mul_cancel₀ _ hg.pos.ne', hh, hj, ← hf.weightedMean_cancel]
  ring

theorem linear_change (hv : SamplingWeight P v) (he : ∀ x, g x = a * f x + b * v x)
    (hu : Retention U) :
    weightedMean P U g - weightedMean P U f =
      b * (∫ x, v x ∂P) / (∫ x, g x ∂P) * (weightedMean P U v - weightedMean P U f) := by
  rw [hf.signed_change hg hv.finite he hu, ← hv.weightedMean_cancel]
  ring

theorem linear_tv (hv : SamplingWeight P v) (he : ∀ x, g x = a * f x + b * v x) :
    reportTV P g f = |b * (∫ x, v x ∂P) / (∫ x, g x ∂P)| * reportTV P v f := by
  have hh : (∫ x, g x ∂P) = a * (∫ x, f x ∂P) + b * (∫ x, v x ∂P) := by
    simp_rw [he]
    rw [integral_add (hf.finite.const_mul _) (hv.finite.const_mul _), integral_const_mul,
      integral_const_mul]
  have hd (x) : reportDifference P g f x =
      b * (∫ z, v z ∂P) / (∫ z, g z ∂P) * reportDifference P v f x := by
    unfold reportDifference
    rw [he x]
    field_simp [hf.pos.ne', hg.pos.ne', hv.pos.ne']
    rw [hh]
    ring
  simp only [reportTV, hd, abs_mul, integral_const_mul, mul_div_assoc]

theorem tv_triangle (hv : SamplingWeight P v) :
    reportTV P f g ≤ reportTV P f v + reportTV P v g := by
  obtain ⟨G, hm, hh⟩ := hf.attain_tv hg
  rw [massShare_eq _ _ hm, massShare_eq _ _ hm] at hh
  have hu := Retention.event hm
  linarith only [hh, hf.le_tv hv hu, hv.le_tv hg hu]

theorem tv_distance (hv : SamplingWeight P v) :
    |reportTV P f g - reportTV P f v| ≤ reportTV P g v := by
  rw [abs_sub_le_iff, sub_le_iff_le_add, sub_le_iff_le_add]
  constructor
  · rw [add_comm, reportTV_comm P g v]
    exact hf.tv_triangle hg hv
  rw [add_comm]
  exact hf.tv_triangle hv hg

end SamplingWeight
end Rati.Learning
