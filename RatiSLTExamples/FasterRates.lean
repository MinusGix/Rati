/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FasterDistance
import RatiSLTExamples.SignalProduct

/-!
# Sharp rates at the lower speed endpoint for interior signals
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Set BinaryEvidence ProbeRates

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
  {ν : Measure ℝ} [IsFiniteMeasure ν] {x y b : ℝ} {f : U → ℝ} {q : ℕ} {M : ℝ → ℝ}
  (hf : SignalMass μ f x 0) (hg : SignalMass μ f y 0)
  (hν : FasterMass ν b q M) (hxy : |x| < |y|) (hy : |y| ≤ 1)
  (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))

include hf hg hν hxy hy hx' hb

theorem faster_local :
    LocalRates (μ.prod ν) (path x b) (curve f) (pair b) (fun n => 10 * info b n)
      (discrepancy f x b) (fasterStrip f x b) (stripScale b 0 M) := by
  have hx := hxy.le.trans hy
  obtain ⟨a,ha,hl⟩ := faster_volume hg hν hxy hy hx' hb
  obtain ⟨B,hB,hu⟩ := level_volume hf hν.toSpeedEnvelope hx hx' hb
  refine LocalRates.of_volumes (prior_detection hf hν.toSpeedEnvelope hx hx' hb)
    (hν.scale_pos hb _) ha hB hl (C := 2 * 10 + 2 * 1440) ?_ hu
  filter_upwards [eventually_valid hb,center_inside hxy hb] with n h hn
  filter_upwards [ae_restrict_mem (measurable_fasterStrip hf.measurable x b n)] with w hw
  exact h.faster_distance hx hw ((hn _ hw.1).trans hy)

omit hg hν hxy hy in
theorem faster_signal_bounds (hx : |x| ≤ 1) :
    LossBounds (μ.prod ν) (discrepancy f x b) (fasterStrip f x b)
      (signalLoss (fun w => f w.1) x) (fun n => rewardWidth b n ^ 2) := by
  have hz := signal_loss_bounds (ν := ν) hf hx hx' hb
  refine ⟨hz.integrable,hz.nonneg,hz.positive,
    ⟨(|x|/4)^2,sq_pos_of_pos (div_pos (abs_pos.mpr hx') (by norm_num)),?_⟩,hz.upper⟩
  filter_upwards [eventually_valid hb] with n h
  filter_upwards [ae_restrict_mem (measurable_fasterStrip hf.measurable x b n)] with w hw
  exact (h.faster_losses hw).1

omit hg hν hxy hy in
theorem faster_speed_bounds (hx : |x| ≤ 1) :
    LossBounds (μ.prod ν) (discrepancy f x b) (fasterStrip f x b)
      (speedLoss Prod.snd b) (fun n => speedWidth b n ^ 2) := by
  have ht := speed_loss_bounds (ν := ν) hf hx hx' hb
  refine ⟨ht.integrable,ht.nonneg,ht.positive,⟨1,zero_lt_one,?_⟩,ht.upper⟩
  filter_upwards [eventually_valid hb] with n h
  filter_upwards [ae_restrict_mem (measurable_fasterStrip hf.measurable x b n)] with w hw
  rw [one_mul]
  exact (h.faster_losses hw).2

theorem faster_rates : SharpAt μ f ν x b (stripScale b 0 M) := by
  have h := faster_local hf hg hν hxy hy hx' hb
  have hx := hxy.le.trans hy
  obtain ⟨h₁,h₁'⟩ := h.risk (faster_signal_bounds hf hx' hb hx)
  obtain ⟨h₂,h₂'⟩ := h.risk (faster_speed_bounds hf hx' hb hx)
  exact ⟨h.evidence,h₁,h₂,h₁',h₂'⟩

omit hf hg hxy hy in
theorem faster_both (hi : |x| < 1) :
    SharpAt flat id ν x b (stripScale b 0 M) ∧
      SharpAt cube productSignal ν x b (stripScale b 0 M) := by
  have : IsFiniteMeasure cube := isFiniteMeasure_restrict.mpr box_finite
  let z := (|x|+1)/2
  have hp : 0 < z := by unfold z; positivity
  have hl : |x| < |z| := by rw [abs_of_pos hp]; unfold z; linarith
  have hu : |z| < 1 := by rw [abs_of_pos hp]; unfold z; linarith
  have h₁ : SignalMass cube productSignal x 0 := by
    simpa only [productOrder,ite_eq_right hi.ne] using latent_mass hi.le hx'
  have h₂ : SignalMass cube productSignal z 0 := by
    simpa only [productOrder,ite_eq_right hu.ne] using latent_mass hu.le hp.ne'
  exact ⟨faster_rates (direct_mass hi.le) (direct_mass hu.le) hν hl hu.le hx' hb,
    faster_rates h₁ h₂ hν hl hu.le hx' hb⟩

end Rati.SLT.DiscountProbe.Ages.SpeedBand
