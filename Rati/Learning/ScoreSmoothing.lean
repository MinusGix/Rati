/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.OrderedGain
import Rati.Learning.PowerCDF

/-! # Mixing a cutoff with a gradual decrease in retention

The gradual rule uses the same observable score, possibly in a
different unit. When it covers two useful cutoffs its gain is bounded
below even if the primary cutoff misses the region of separation.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Set

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g Z U V : Ω → ℝ}
  {a b r s c : ℝ}
variable {q t : ℝ}

def softCut (Z : Ω → ℝ) (x : Ω) := 1 - clipUnit (Z x)

def mixRule (U V : Ω → ℝ) (t : ℝ) (x : Ω) := (1 - t) * U x + t * V x

theorem clipUnit_mono : Monotone clipUnit := fun _ _ h =>
  max_le_max le_rfl (min_le_min h le_rfl)

theorem Retention.softCut (hz : Measurable Z) : Retention (softCut Z) :=
  (show Retention (fun x => clipUnit (Z x)) from
    ⟨measurable_const.max (hz.min measurable_const), fun _ => clipUnit_mem _⟩).compl

theorem Retention.mixRule (hu : Retention U) (hv : Retention V) (ht : t ∈ Icc (0 : ℝ) 1) :
    Retention (mixRule U V t) := by
  have hl := sub_nonneg.mpr ht.2
  refine ⟨(measurable_const.mul hu.measurable).add (measurable_const.mul hv.measurable), ?_⟩
  intro x
  refine ⟨add_nonneg (mul_nonneg hl (hu.unit x).1) (mul_nonneg ht.1 (hv.unit x).1), ?_⟩
  exact (add_le_add (mul_le_of_le_one_right hl (hu.unit x).2)
    (mul_le_of_le_one_right ht.1 (hv.unit x).2)).trans_eq (sub_add_cancel 1 t)

theorem SamplingWeight.mixRule (hf : SamplingWeight P f) (hu : Retention U) (hv : Retention V)
    (t : ℝ) :
    weightedMean P (mixRule U V t) f =
      (1 - t) * weightedMean P U f + t * weightedMean P V f := by
  simp only [weightedMean, Rati.Learning.mixRule, add_mul, mul_assoc]
  rw [integral_add ((hf.mul hu).const_mul _) ((hf.mul hv).const_mul _),
    integral_const_mul, integral_const_mul, add_div, mul_div_assoc, mul_div_assoc]

namespace OrderedReports

variable (h : OrderedReports P f g Z)
include h

theorem soft_nonneg :
    weightedMean P (softCut Z) g ≤ weightedMean P (softCut Z) f :=
  h.decreasing (Retention.softCut h.measurable) fun _ _ hxy => sub_le_sub le_rfl (clipUnit_mono hxy)

theorem soft_lower (hq : q ∈ Icc (0 : ℝ) 1) (he : ∀ x, V x = q * Z x)
    (hr : 0 ≤ r) (hrs : r ≤ s) (hs : s ≤ 1) (hc : 0 ≤ c)
    (h₁ : c ≤ weightedMean P (belowScore Z r) f - weightedMean P (belowScore Z r) g)
    (h₂ : c ≤ weightedMean P (belowScore Z s) f - weightedMean P (belowScore Z s) g) :
    q * (s - r) * c ≤ weightedMean P (softCut V) f - weightedMean P (softCut V) g := by
  have hv : Measurable V := by
    rw [funext he]
    exact measurable_const.mul h.measurable
  have hm {x y} (hxy : Z x ≤ Z y) : V x ≤ V y := by
    rw [he, he]
    exact mul_le_mul_of_nonneg_left hxy hq.1
  have hh {x : ℝ} (hx : 0 ≤ x) (hx' : x ≤ 1) : clipUnit (q * x) = q * x :=
    clipUnit_eq ⟨mul_nonneg hq.1 hx, (mul_le_of_le_one_right hq.1 hx').trans hq.2⟩
  rw [show q * (s - r) = (1 - q * r) - (1 - q * s) by ring]
  refine h.drop_gain (Retention.softCut hv) (fun _ _ hxy =>
    sub_le_sub le_rfl (clipUnit_mono (hm hxy))) hrs ?_ ?_ hc h₁ h₂
  · intro x hx
    rw [softCut, he, ← hh hr (hrs.trans hs)]
    exact sub_le_sub le_rfl (clipUnit_mono (mul_le_mul_of_nonneg_left hx hq.1))
  intro x hx
  rw [softCut, he, ← hh (hr.trans hrs) hs]
  exact sub_le_sub le_rfl (clipUnit_mono (mul_le_mul_of_nonneg_left hx.le hq.1))

end OrderedReports
end Rati.Learning
