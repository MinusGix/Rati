/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Screening

/-! # Leading means and changes of sampling weight

An equivalent for a mean can be transferred by nonnegative
pointwise comparisons with small integrated errors. The same
comparison controls every bounded retention decision after
normalizing the two weights to have total mass one.
-/

noncomputable section
namespace Rati.Learning
open MeasureTheory Filter Set
open scoped Topology

variable {Ω ι : Type*} [MeasurableSpace Ω] {P : Measure Ω} {L : Filter ι}
  {f g u v w : ι → Ω → ℝ} {s t a : ι → ℝ} {ε : ℝ}

structure LeadingWeight (P : Measure Ω) (L : Filter ι) (f : ι → Ω → ℝ) (s : ι → ℝ) : Prop where
  scale : ∀ᶠ i in L, 0 < s i
  valid : ∀ᶠ i in L, Integrable (f i) P ∧ ∀ ω, 0 ≤ f i ω
  mean : Tendsto (fun i => (∫ ω, f i ω ∂P) / s i) L (𝓝 1)

def RelativeL1 (P : Measure Ω) (L : Filter ι) (f g : ι → Ω → ℝ) (s : ι → ℝ) :=
  Tendsto (fun i => (∫ ω, |f i ω - g i ω| ∂P) / s i) L (𝓝 0)

theorem weightedMean_scale (P : Measure Ω) (U f : Ω → ℝ) {c : ℝ} (hc : c ≠ 0) :
    weightedMean P U (fun ω => c * f ω) = weightedMean P U f := by
  simp only [weightedMean, mul_left_comm (U _) c, integral_const_mul, mul_div_mul_left _ _ hc]

namespace LeadingWeight

variable (h : LeadingWeight P L f s)
include h

theorem sampling : ∀ᶠ i in L, SamplingWeight P (f i) := by
  filter_upwards [h.scale, h.valid, h.mean.eventually (lt_mem_nhds zero_lt_one)]
    with i hi hv hm
  exact ⟨hv.2, hv.1, (zero_mul _).symm.trans_lt ((lt_div_iff₀ hi).mp hm)⟩

theorem rescale (ht : ∀ᶠ i in L, 0 < t i)
    (he : Tendsto (fun i => s i / t i) L (𝓝 1)) :
    LeadingWeight P L f t := by
  have hh := h.mean.mul he
  rw [one_mul] at hh
  refine ⟨ht, h.valid, hh.congr' ?_⟩
  filter_upwards [h.scale] with i hi
  rw [← mul_div_assoc, div_mul_cancel₀ _ hi.ne']

theorem transfer (hu : ∀ᶠ i in L, Integrable (u i) P ∧ ∀ ω, 0 ≤ u i ω)
    (he : RelativeL1 P L u f s) : LeadingWeight P L u s := by
  refine ⟨h.scale, hu, ?_⟩
  unfold RelativeL1 at he
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [h.scale, h.valid, hu, he.eventually (gt_mem_nhds (half_pos hε)),
    Metric.tendsto_nhds.mp h.mean _ (half_pos hε)] with i hi hf hv h₁ h₂
  refine (dist_triangle _ ((∫ ω, f i ω ∂P) / s i) _).trans_lt
    ((add_lt_add (lt_of_le_of_lt ?_ h₁) h₂).trans_eq (add_halves _))
  rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hi, ← integral_sub hv.1 hf.1]
  exact div_le_div_of_nonneg_right abs_integral_le_integral_abs hi.le

theorem sandwich (hg : LeadingWeight P L g s)
    (hu : ∀ᶠ i in L, Integrable (u i) P ∧ ∀ ω, 0 ≤ u i ω)
    (hv : ∀ᶠ i in L, Integrable (v i) P ∧ ∀ ω, 0 ≤ v i ω)
    (hw : ∀ᶠ i in L, Integrable (w i) P)
    (hev : Tendsto (fun i => (∫ ω, v i ω ∂P) / s i) L (𝓝 0))
    (hew : Tendsto (fun i => (∫ ω, w i ω ∂P) / s i) L (𝓝 0))
    (hb : ∀ᶠ i in L, ∀ ω, f i ω - v i ω ≤ u i ω ∧ u i ω ≤ g i ω + w i ω) :
    LeadingWeight P L u s ∧ RelativeL1 P L u f s := by
  suffices he : RelativeL1 P L u f s from ⟨h.transfer hu he, he⟩
  have hh := ((hg.mean.add hew).sub h.mean).add (hev.const_mul 2)
  rw [add_zero, sub_self, mul_zero, add_zero] at hh
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [h.scale] with i hi
    exact div_nonneg (integral_nonneg fun _ => abs_nonneg _) hi.le
  filter_upwards [h.scale, h.valid, hg.valid, hu, hv, hw, hb]
    with i hi hf hg' hu' hv' hw' hb'
  have hj : Integrable (fun ω => g i ω + w i ω) P := hg'.1.add hw'
  have hk : Integrable (fun ω => g i ω + w i ω - f i ω) P := hj.sub hf.1
  rw [← add_div, ← sub_div, ← mul_div_assoc, ← add_div, ← integral_const_mul,
    ← integral_add hg'.1 hw', ← integral_sub hj hf.1,
    ← integral_add hk (hv'.1.const_mul 2)]
  refine div_le_div_of_nonneg_right (integral_mono (hu'.1.sub hf.1).abs
    (hk.add (hv'.1.const_mul 2)) fun ω => ?_) hi.le
  dsimp only
  obtain ⟨hl, hr⟩ := hb' ω
  rw [abs_le]
  constructor <;> linarith only [hl, hr, hv'.2 ω]

theorem uniform (hg : LeadingWeight P L g s) (he : RelativeL1 P L f g s) (hε : 0 < ε) :
    ∀ᶠ i in L, ∀ U : Ω → ℝ, Retention U →
      |weightedMean P U (f i) - weightedMean P U (g i)| < ε := by
  have hh := (Tendsto.const_mul 2 he).div h.mean one_ne_zero
  rw [mul_zero, zero_div] at hh
  filter_upwards [h.sampling, hg.sampling, h.scale, hh.eventually (gt_mem_nhds hε)]
    with i hf hg' hi he' U hu
  rw [Pi.div_apply, ← mul_div_assoc, div_div_div_cancel_right₀ hi.ne'] at he'
  refine lt_of_le_of_lt (normalized_gap hf.pos hg'.pos ?_ ?_ ?_) he'
  · exact ⟨integral_nonneg fun ω => mul_nonneg (hu.unit ω).1 (hg'.nonneg ω),
      integral_mono (hg'.mul hu) hg'.finite fun ω =>
        mul_le_of_le_one_left (hg'.nonneg ω) (hu.unit ω).2⟩
  · rw [← integral_sub (hf.mul hu) (hg'.mul hu)]
    refine abs_integral_le_integral_abs.trans (integral_mono
      ((hf.mul hu).sub (hg'.mul hu)).abs (hf.finite.sub hg'.finite).abs fun ω => ?_)
    dsimp only
    rw [← mul_sub, abs_mul, abs_of_nonneg (hu.unit ω).1]
    exact mul_le_of_le_one_left (abs_nonneg _) (hu.unit ω).2
  rw [← integral_sub hf.finite hg'.finite]
  exact abs_integral_le_integral_abs

end LeadingWeight
end Rati.Learning
