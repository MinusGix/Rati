/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OriginAlignment
import RatiSLT.CountSupport

/-! # Why the original reciprocal price fails at the zero cutoff

In the exact information coordinate the old price corresponds to a
squared-score threshold that diverges like log t. The direct price
1/t leads to eventual safety. The latent rule deploys on arbitrarily
long intervals of bounded raw scores.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning Rati.Learning.Occupation MeasureTheory Set Filter Local Real Tube NormalBand
open scoped Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}
variable {a b c x y t B δ ε : ℝ} {i n : ℕ}
variable {k m : ℕ} {r e s p l u v : ℝ}
open ProductModel BinaryEvidence

def zeroThreshold (b : ℝ) := log (2 + b) - logShift 0 - b * log ((2 + b) / b)

theorem threshold_error (hb : 0 < b) :
    0 ≤ zeroThreshold b - (log (2 + b) - logShift 0 - 2) ∧
    zeroThreshold b - (log (2 + b) - logShift 0 - 2) ≤ 4 / (2 + b) := by
  have hp : 0 < (2 + b) / b := by positivity
  have hu := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos hp) hb.le
  have hl := mul_le_mul_of_nonneg_left (one_sub_inv_le_log_of_pos hp) hb.le
  rw [mul_sub, mul_div_cancel₀ _ hb.ne'] at hu
  rw [inv_div] at hl
  have he : b * (1 - b / (2 + b)) = 2 - 4 / (2 + b) := by field_simp; ring
  rw [he] at hl
  unfold zeroThreshold
  constructor <;> linarith only [hu, hl]

theorem zeroThreshold_top : Tendsto zeroThreshold atTop atTop := by
  have hh := tendsto_log_atTop.comp
    (tendsto_atTop_add_const_left _ 2 (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop))
  refine tendsto_atTop_mono' atTop ?_ (tendsto_atTop_add_const_right _ (-logShift 0 - 2) hh)
  filter_upwards [eventually_gt_atTop 0] with b hb
  change log (2 + b) + _ ≤ zeroThreshold b
  linarith only [(threshold_error hb).1]

theorem zeroThreshold_eq (hb : 1 < b) (hl : 1 ≤ log (2 + b) - logShift 0) :
    originLatentPrice b (zeroThreshold b) = reciprocalPrice (2 + b) (logShift 0) := by
  have hp := zero_lt_one.trans hb
  have hc := sub_pos.mpr ((div_lt_one hp).mpr hb)
  have he : log b - logShift 0 - zeroThreshold b / b =
      (1 - 1 / b) * (log (2 + b) - logShift 0) := by
    rw [zeroThreshold, log_div (by positivity) hp.ne']
    field_simp
    ring
  rw [originLatentPrice, he, max_eq_right (le_mul_of_one_le_right hc.le hl),
    reciprocalPrice, ← mul_div_mul_left 1 (log (2 + b) - logShift 0) hc.ne', mul_one]

def zeroPrice (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  reciprocalPrice (H.timePath X i ω) (logShift 0)

def zeroConflict (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :=
  H.conflict X ω i (1 / H.timePath X i ω) (H.zeroPrice X ω i)

theorem Typical.direct_zero_price (h : H.Typical X ω) :
    ∀ᶠ i in atTop, 1 / H.timePath X i ω < H.directPath X i ω := by
  filter_upwards [h.direct_strict] with i hi
  exact (div_lt_iff₀' (zero_lt_two.trans_le (H.time_ge X i ω))).mpr hi

theorem Typical.zero_price_eq (h : H.Typical X ω) :
    ∀ᶠ i in atTop, H.zeroPrice X ω i = H.originL X ω (zeroThreshold (H.infoPath X ω i)) i := by
  filter_upwards [h.info_top.eventually (eventually_gt_atTop 1),
    h.approx.log_top.eventually (eventually_ge_atTop (1 + logShift 0))] with i hb he
  exact (zeroThreshold_eq hb (le_sub_iff_add_le.mpr he)).symm

theorem HarmonicPath.zero_deploy (h : H.HarmonicPath X ω) (B : ℝ) :
    ∀ᶠ i in atTop, |H.scorePath 0 X i ω| ≤ B → H.latentPath X i ω < H.zeroPrice X ω i := by
  have ht := zeroThreshold_top.comp h.toTypical.info_top
  filter_upwards [h.toTypical.origin_estimate (sublinear_of_harmonic h.order) 0 1,
    h.toTypical.info_top.eventually (eventually_gt_atTop 1), h.toTypical.zero_price_eq,
    ht.eventually (eventually_gt_atTop (B ^ 2 + 1))] with i he hb hl hr hh
  obtain ⟨e, _, _, _, hu, hv⟩ := he
  rw [hl, originL, (latent_origin_iff hb (H.latentPath_mem X ω i) _).1]
  refine hu.trans_lt (lt_trans ?_ hr)
  rw [pow_zero, one_mul] at hv
  exact add_lt_add_of_le_of_lt (sq_le_sq.mpr (hh.trans (le_abs_self _))) hv

theorem SlowPath.zero_safe (h : H.SlowPath X ω) :
    Dwell (fun i => H.timePath X i ω) (fun i => H.zeroPrice X ω i < H.latentPath X i ω) := by
  have hv := h.toTypical.inverse_accuracy (by norm_num : (0 : ℝ) < 1)
  simp only [rpow_zero, one_mul] at hv
  have hl : logShift 0 < logShift 1 := logShift_report.lt.mpr (by simp)
  apply (h.stable (StableAt.gt continuous_logShift hv hl)).mono
  filter_upwards [h.approx.log_top.eventually (eventually_gt_atTop (logShift 0))] with i hi hh
  have hp : 0 < H.zeroPrice X ω i := one_div_pos.mpr (sub_pos.mpr hi)
  rw [inverse_lt_latent H X ω i hp, zeroPrice, inverse_reciprocal]
  exact hh

structure OriginPath (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) : Prop
    extends H.TangentPath X ω where
  support : LocalSupport (fun i => H.scorePath 0 X i ω) (fun i => H.timePath X i ω)
  profile : PrefixSupport (fun i => H.scorePath 0 X i ω)

theorem Follows.ae_origin [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H 0 X) (hb : H.Bounded) :
    ∀ᵐ ω ∂P, HarmonicOrder (H.infoStep X ω) → H.OriginPath X ω := by
  filter_upwards [hx.ae_tangent hb, hx.ae_offset hb 0, hx.ae_count_support hb 0]
    with ω hh ht he hw
  have hu := ht (growing_of_harmonic hw) (small_of_harmonic hw)
  have hv := he hw
  have h₀ : H.offset X ω 0 = fun i => H.scorePath 0 X i ω := by
    funext i
    simp [offset]
  rw [h₀] at hu hv
  exact ⟨hh hw, hu, hv.prefix⟩

namespace OriginPath
variable (h : H.OriginPath X ω)
include h

theorem zero_intervals :
    Dwell (fun i => H.timePath X i ω) (fun i =>
      1 / H.timePath X i ω < H.directPath X i ω ∧ H.latentPath X i ω < H.zeroPrice X ω i) ∧
    Dwell (fun i => H.timePath X i ω) (fun i =>
      1 / H.timePath X i ω < H.directPath X i ω ∧ H.zeroPrice X ω i < H.latentPath X i ω) := by
  constructor
  · apply (h.support.dwell 0 zero_lt_one).mono
    filter_upwards [h.toTypical.direct_zero_price, h.toHarmonicPath.zero_deploy 1] with i hi he hu
    rw [sub_zero] at hu
    exact ⟨hi, he hu.le⟩
  apply h.toSlowPath.zero_safe.mono
  filter_upwards [h.toTypical.direct_zero_price] with i hi hh using ⟨hi, hh⟩

theorem zero_latent :
    AllFrequencies Occupation.count (fun i =>
      1 / H.timePath X i ω < H.directPath X i ω ∧ H.latentPath X i ω < H.zeroPrice X ω i) :=
  h.zero_intervals.1.all (h.zero_intervals.2.mono
    (Eventually.of_forall fun _ hp hq => hp.2.not_gt hq.2)) h.toSupportedPath.clock
    (harmonic_gain h.order)

theorem zero_counts : AllFrequencies Occupation.count (H.zeroConflict X ω) := by
  refine Dwell.all (h.zero_intervals.1.mono ?_) (h.zero_intervals.2.mono ?_)
    h.toSupportedPath.clock (harmonic_gain h.order)
  · filter_upwards with i he using Or.inr ⟨he.2.le, he.1.le⟩
  filter_upwards with i hi hh
  exact hh.elim (fun he => hi.1.not_ge he.1) (fun he => hi.2.not_ge he.1)

end OriginPath

theorem TangentPath.origin_safety (h : H.TangentPath X ω) :
    UniformRare Occupation.count (fun r i => r ≤ 0 ∧
      (H.directPath X i ω ≤ H.originD X ω r i ∨ H.latentPath X i ω ≤ H.originL X ω r i)) := by
  apply (h.origin_aligned 0).eventually_mono count_weights
  filter_upwards with i r hr
  refine ⟨hr.1, fun hh => ?_⟩
  rcases hh with he | he
  · exact he.1.not_ge (hr.1.trans (sq_nonneg _))
  exact hr.2.elim he.2.1.not_ge he.2.2.not_ge

theorem TangentPath.zero_repaired (h : H.TangentPath X ω) :
    Tendsto (fraction Occupation.count (fun i =>
      H.conflict X ω i (1 / H.timePath X i ω) (H.originL X ω 0 i))) atTop (𝓝 0) := by
  let E := fun (_ : ℝ) i => H.conflict X ω i (1 / H.timePath X i ω) (H.originL X ω 0 i)
  suffices UniformRare Occupation.count E from this.limit count_weights 0
  apply (h.origin_safety.map (fun _ : ℝ => 0)).eventually_mono count_weights
  filter_upwards [h.toTypical.direct_zero_price] with i hi _ hh
  exact ⟨le_rfl, Or.inr ((Or.resolve_left hh (fun he => hi.not_ge he.1)).1)⟩

end Rati.SLT.DiscountProbe.ProbePlan
