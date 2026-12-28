/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Screening

/-! # The weighted distance between two retention rules

The maximum and minimum of two rules have the same combined
retention as the original pair. Their gap is the absolute difference
between the two probabilities of retaining a record.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} {f g Z U V : Ω → ℝ} {b : ℝ}

namespace Retention

variable (hu : Retention U) (hv : Retention V)
include hu hv

theorem upper : Retention (fun ω => max (U ω) (V ω)) :=
  ⟨hu.measurable.max hv.measurable, fun ω => ⟨(hu.unit ω).1.trans (le_max_left _ _),
    max_le (hu.unit ω).2 (hv.unit ω).2⟩⟩

theorem lower : Retention (fun ω => min (U ω) (V ω)) :=
  ⟨hu.measurable.min hv.measurable, fun ω => ⟨le_min (hu.unit ω).1 (hv.unit ω).1,
    (min_le_left _ _).trans (hu.unit ω).2⟩⟩

theorem diff : Retention (fun ω => |U ω - V ω|) := by
  refine ⟨continuous_abs.measurable.comp (hu.measurable.sub hv.measurable),
    fun ω => ⟨abs_nonneg _, abs_le.mpr ?_⟩⟩
  obtain ⟨h₁, h₂⟩ := hu.unit ω
  obtain ⟨h₃, h₄⟩ := hv.unit ω
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

end Retention

namespace SamplingWeight

variable (h : SamplingWeight P f) (hu : Retention U) (hv : Retention V)
include h hu hv

theorem lattice_add :
    weightedMean P (fun ω => max (U ω) (V ω)) f +
      weightedMean P (fun ω => min (U ω) (V ω)) f = weightedMean P U f + weightedMean P V f := by
  simp only [weightedMean, ← add_div,
    ← integral_add (h.mul (hu.upper hv)) (h.mul (hu.lower hv)),
    ← integral_add (h.mul hu) (h.mul hv)]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun _ => ?_)
  dsimp only
  rw [← add_mul, max_add_min, add_mul]

theorem lattice_sub :
    weightedMean P (fun ω => max (U ω) (V ω)) f -
      weightedMean P (fun ω => min (U ω) (V ω)) f = weightedMean P (fun ω => |U ω - V ω|) f := by
  simp only [weightedMean, ← sub_div, ← integral_sub (h.mul (hu.upper hv)) (h.mul (hu.lower hv))]
  congr 1
  refine integral_congr_ae (ae_of_all _ fun _ => ?_)
  dsimp only
  rw [← sub_mul, max_sub_min_eq_abs, abs_sub_comm]

theorem distance : |weightedMean P U f - weightedMean P V f| ≤
    weightedMean P (fun ω => |U ω - V ω|) f := by
  rw [← h.lattice_sub hu hv, abs_le]
  have h₁ := h.mono hu (hu.upper hv) fun _ => le_max_left _ _
  have h₂ := h.mono hv (hu.upper hv) fun _ => le_max_right _ _
  have h₃ := h.mono (hu.lower hv) hu fun _ => min_le_left _ _
  have h₄ := h.mono (hu.lower hv) hv fun _ => min_le_right _ _
  constructor <;> linarith only [h₁, h₂, h₃, h₄]

omit h hu hv in
theorem tendsto_of_distance {ι : Type*} {L : Filter ι} {f U V : ι → Ω → ℝ} {B : ι → ℝ}
    (hf : ∀ᶠ i in L, SamplingWeight P (f i)) (hu : ∀ᶠ i in L, Retention (U i))
    (hv : ∀ᶠ i in L, Retention (V i))
    (hd : Tendsto (fun i => weightedMean P (fun ω => |U i ω - V i ω|) (f i)) L (𝓝 0))
    (ht : Tendsto (fun i => weightedMean P (V i) (f i) - B i) L (𝓝 0)) :
    Tendsto (fun i => weightedMean P (U i) (f i) - B i) L (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε he => ?_
  filter_upwards [hf, hu, hv, hd.eventually (gt_mem_nhds (half_pos he)),
    Metric.tendsto_nhds.mp ht _ (half_pos he)] with i hi hu' hv' h₁ h₂
  rw [Real.dist_eq, sub_zero] at h₂ ⊢
  exact (abs_sub_le _ (weightedMean P (V i) (f i)) _).trans_lt
    ((add_lt_add ((hi.distance hu' hv').trans_lt h₁) h₂).trans_eq (add_halves _))

end SamplingWeight
end Rati.Learning
