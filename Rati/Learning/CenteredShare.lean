/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ReportContrast

/-! # Centering a signed change of report

Subtract the retained share under f from the rule U before integrating
against the signed weight v. This removes any multiple of f and makes
a one-sided approximation with known mass control all retention rules.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g Z U : Ω → ℝ} {a b t : ℝ}
variable {v w : Ω → ℝ} {s : ℝ}

def centeredShare (P : Measure Ω) (U f v : Ω → ℝ) :=
  (∫ x, U x * v x ∂P) - weightedMean P U f * (∫ x, v x ∂P)

namespace Retention

theorem integrable_mul (hu : Retention U) (hv : Integrable v P) :
    Integrable (fun x => U x * v x) P :=
  hv.bdd_mul hu.measurable.aestronglyMeasurable (c := 1)
    (ae_of_all _ fun x => (Real.norm_of_nonneg (hu.unit x).1).trans_le (hu.unit x).2)

end Retention

namespace SamplingWeight

variable (hf : SamplingWeight P f) (hu : Retention U)

include hf hu

theorem centered_compl (hv : Integrable v P) :
    centeredShare P (fun x => 1 - U x) f v = -centeredShare P U f v := by
  rw [centeredShare, centeredShare, hf.compl hu]
  simp only [sub_mul, one_mul, integral_sub hv (hu.integrable_mul hv)]
  ring

theorem centered_close (hv : Integrable v P) (hw : Integrable w P) (hle : ∀ x, v x ≤ w x) :
    |centeredShare P U f w - centeredShare P U f v| ≤ (∫ x, w x ∂P) - ∫ x, v x ∂P := by
  have hm := integral_mono hv hw hle
  have hl := integral_mono (hu.integrable_mul hv) (hu.integrable_mul hw)
    (fun x => mul_le_mul_of_nonneg_left (hle x) (hu.unit x).1)
  have hh := integral_mono (hu.compl.integrable_mul hv) (hu.compl.integrable_mul hw)
    (fun x => mul_le_mul_of_nonneg_left (hle x) (hu.compl.unit x).1)
  simp only [sub_mul, one_mul, integral_sub hv (hu.integrable_mul hv),
    integral_sub hw (hu.integrable_mul hw)] at hh
  have hx := mul_nonneg (hf.mem hu).1 (sub_nonneg.mpr hm)
  have hy := mul_le_of_le_one_left (sub_nonneg.mpr hm) (hf.mem hu).2
  rw [centeredShare, centeredShare, abs_le]
  constructor <;> linarith only [hl, hh, hx, hy]

theorem centered_power (hg : SamplingWeight P g) (a b : ℝ) :
    centeredShare P U f (fun x => (f x - g x / a) / b) =
      (∫ x, g x ∂P) / a / b * (weightedMean P U f - weightedMean P U g) := by
  simp only [centeredShare, ← mul_div_assoc, mul_sub]
  rw [integral_div, integral_sub (hf.mul hu) ((hg.mul hu).div_const _), integral_div,
    integral_div, integral_sub hf.finite (hg.finite.div_const _), integral_div,
    ← hf.weightedMean_cancel, ← hg.weightedMean_cancel]
  ring

theorem centered_bound (hg : SamplingWeight P g) (hw : Integrable w P)
    (hs : 0 < s) (hle : ∀ x, (f x - g x / a) / b ≤ w x) (hi : (∫ x, w x ∂P) ≤ s) :
    |centeredShare P U f w / s -
      ((∫ x, g x ∂P) / (s * a) / b) * (weightedMean P U f - weightedMean P U g)| ≤
    1 - ((∫ x, f x ∂P) / s - (∫ x, g x ∂P) / (s * a)) / b := by
  have hv : Integrable (fun x => (f x - g x / a) / b) P :=
    (hf.finite.sub (hg.finite.div_const _)).div_const _
  have hh := (hf.centered_close hu hv hw hle).trans (sub_le_sub hi le_rfl)
  rw [hf.centered_power hu hg, integral_div, integral_sub hf.finite (hg.finite.div_const _),
    integral_div] at hh
  have hl := div_le_div_of_nonneg_right hh hs.le
  rw [← abs_of_nonneg hs.le, ← abs_div, abs_of_nonneg hs.le, sub_div, sub_div, div_self hs.ne']
    at hl
  convert hl using 2 <;> ring

end SamplingWeight
end Rati.Learning
