/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CornerLoss

/-!
# Sharp rates under a constraint on compensation
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open MeasureTheory Filter Set BinaryEvidence

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
  {ν : Measure ℝ} [IsFiniteMeasure ν] {x b : ℝ}
  {k q : ℕ} {f : U → ℝ} {M : ℝ → ℝ} {T : ℕ → Set (U × ℝ)}
  (hf : SignalMass μ f x k) (he : SpeedEnvelope ν b q M) (hν : FasterMass ν b q M)
  (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))
  (hs : ∀ᵐ α ∂ν, constrained x b α)

/-- The set T will be the rectangle or its slice at exactly b. -/
def inwardRegion (f : U → ℝ) (x b : ℝ) (T : ℕ → Set (U × ℝ)) : Prop :=
  ∀ᶠ n in atTop, MeasurableSet (T n) ∧
    T n ⊆ insideSignal f x b n ×ˢ Icc b (b + 2 * cornerWidth b n)

theorem rectangle_region (hf : Measurable f) (x : ℝ) (hb : b ∈ Icc 0 (1 / 2)) :
    inwardRegion f x b (rectangle f x b) := by
  filter_upwards [eventually_valid hb] with n h
  refine ⟨measurable_rectangle hf _ _ _, fun w hw => ⟨hw.1,?_,hw.2.2⟩⟩
  linarith only [hw.2.1,h.corner_pos]

include hf hx hx' hb hs

include he in
theorem constrained_local (ht : inwardRegion f x b T)
    (hl : ∃ a > (0 : ℝ), ∀ᶠ n in atTop,
      a * cornerScale b k M n ≤ (μ.prod ν).real (T n)) :
    LocalRates (μ.prod ν) (path x b) (curve f) (pair b) (fun n => 10 * info b n)
      (discrepancy f x b) T (cornerScale b k M) := by
  obtain ⟨c,hc,hu⟩ := corner_level_volume hf he hx hx' hb hs
  obtain ⟨a,ha,hl⟩ := hl
  refine LocalRates.of_volumes (prior_detection hf he hx hx' hb)
    (he.corner_scale_pos hb _) ha hc hl (C := 160) ?_ hu
  filter_upwards [eventually_valid hb,ht] with n h hn
  filter_upwards [ae_restrict_mem hn.1] with w hw
  obtain ⟨h₁,hl',hu'⟩ := hn.2 hw
  exact h.forward_distance hx (h.inward_bounds hx h₁).2 hl' (by linarith only [hu'])

theorem constrained_signal_bounds (ht : inwardRegion f x b T) :
    LossBounds (μ.prod ν) (discrepancy f x b) T (signalLoss (fun w => f w.1) x)
      (fun n => noise b n ^ 2) := by
  have h₀ := signal_loss_bounds (ν := ν) hf hx hx' hb
  have hu : ∀ᵐ w ∂μ.prod ν, |f w.1| ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hf.bounded
  refine ⟨h₀.integrable,h₀.nonneg,
    (eventually_valid hb).mono fun _ h => sq_pos_of_pos h.noise_pos,
    ⟨(|x|/2)^2,sq_pos_of_pos (half_pos (abs_pos.mpr hx')),?_⟩,
    ⟨cornerSignalConstant x,cornerSignalConstant_pos hx',?_⟩⟩
  · filter_upwards [eventually_valid hb,ht] with n h hn
    filter_upwards [ae_restrict_mem hn.1] with w hw
    have hl := (h.inward_bounds hx (hn.2 hw).1).1.trans (abs_sub_abs_le_abs_sub _ _)
    rw [abs_sub_comm] at hl
    rw [signalLoss,← mul_pow,← sq_abs (f w.1 - x)]
    exact pow_le_pow_left₀ (mul_nonneg (by positivity) h.noise_pos.le) hl 2
  filter_upwards [eventually_valid hb] with n h
  filter_upwards [hu,Measure.quasiMeasurePreserving_snd.ae hs] with w hw ha
  rw [signalLoss,abs_of_nonneg (sq_nonneg _)]
  exact h.corner_signal (w := (f w.1,w.2)) hx hx' hw ha

theorem constrained_speed_bounds :
    LossBounds (μ.prod ν) (discrepancy f x b) (rectangle f x b) (speedLoss Prod.snd b)
      (fun n => cornerWidth b n ^ 2) := by
  have h₀ := speed_loss_bounds (ν := ν) hf hx hx' hb
  have hu : ∀ᵐ w ∂μ.prod ν, |f w.1| ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hf.bounded
  refine ⟨h₀.integrable,h₀.nonneg,
    (eventually_valid hb).mono fun _ h => sq_pos_of_pos h.corner_pos,
    ⟨1,zero_lt_one,?_⟩,⟨cornerSpeedConstant x,cornerSpeedConstant_pos hx',?_⟩⟩
  · filter_upwards [eventually_valid hb] with n h
    filter_upwards [ae_restrict_mem (measurable_rectangle hf.measurable x b n)] with w hw
    rw [one_mul]
    exact (h.rectangle_losses hx hw).2
  filter_upwards [eventually_valid hb] with n h
  filter_upwards [hu,Measure.quasiMeasurePreserving_snd.ae hs] with w hw ha
  rw [speedLoss,abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  exact h.corner_speed (w := (f w.1,w.2)) hx hx' hw ha

include hν

theorem corner_local :
    LocalRates (μ.prod ν) (path x b) (curve f) (pair b) (fun n => 10 * info b n)
      (discrepancy f x b) (rectangle f x b) (cornerScale b k M) :=
  constrained_local hf hν.toSpeedEnvelope hx hx' hb hs (rectangle_region hf.measurable x hb)
    (rectangle_volume hf hν hx hx' hb)

theorem corner_rates :
    SharpRates μ f ν x b (cornerScale b k M) (noise b) (cornerWidth b) := by
  have h := corner_local hf hν hx hx' hb hs
  obtain ⟨hr,hr'⟩ := h.risk (constrained_signal_bounds hf hx hx' hb hs
    (rectangle_region hf.measurable x hb))
  obtain ⟨ht,ht'⟩ := h.risk (constrained_speed_bounds hf hx hx' hb hs)
  exact ⟨h.evidence,hr,ht,hr',ht'⟩

end Rati.SLT.DiscountProbe.Ages.SpeedBand
