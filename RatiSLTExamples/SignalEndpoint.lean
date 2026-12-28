/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalDecisions
import RatiSLT.ProductMean
import RatiSLTExamples.SignalFactor

/-!
# Decisions when the signal reaches a boundary

The limit cost alone does not determine behavior when the price
also approaches one. The residual cost gap has a first-order scale,
where the squared error of a signal draw has a second-order scale.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Set ProbeRates BinaryEvidence Asymptotics
open scoped Topology

structure EndpointCost (g : ℝ → ℝ) : Prop where
  continuous : Continuous g
  lower : ∃ c > (0 : ℝ), ∀ z : ℝ, |z| ≤ 1 → c * (1-|z|) ≤ 1-g z
  upper : ∃ C > (0 : ℝ), ∀ z : ℝ, |z| ≤ 1 → 1-g z ≤ C * (1-|z|)

theorem square_endpoint : EndpointCost (fun z => z^2) := by
  refine ⟨by fun_prop, ⟨1,zero_lt_one,fun z hz => ?_⟩, ⟨2,by norm_num,fun z _ => ?_⟩⟩
  · linarith only [sq_abs z, mul_le_of_le_one_right (abs_nonneg z) hz]
  linarith only [sq_abs z,sq_nonneg (1-|z|)]

theorem product_endpoint : EndpointCost ProductDecision.cost := by
  refine ⟨ProductDecision.continuous_cost, ⟨1/2,by norm_num,fun z hz => ?_⟩,
    ⟨1,zero_lt_one,fun z _ => ?_⟩⟩
  · linarith only [sq_abs z, mul_le_of_le_one_right (abs_nonneg z) hz,
      (ProductDecision.mean_bounds z).2]
  linarith only [(ProductDecision.mean_bounds z).1]

variable {x b : ℝ} {n : ℕ} {U : Type*} [MeasurableSpace U]
  {f : U → ℝ} {g : ℝ → ℝ} {k q : ℕ} {M : ℝ → ℝ}
  {μ : Measure U} [IsFiniteMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]

omit [MeasurableSpace U] in
theorem Valid.strip_inward (h : Valid b n) (hx : |x| = 1)
    {w : U × ℝ} (hw : w ∈ strip f x b n) (hs : 2 * rewardWidth b n ≤ 1) :
    rewardWidth b n/4 ≤ 1 - |f w.1| := by
  have ht := (abs_sub_abs_le_abs_sub (f w.1) _).trans hw.2
  have he := h.center_shift (x := x) hw.1 hs
  rw [thickness,hx] at ht
  rw [hx] at he
  linarith only [he,ht,h.noise_reward]

theorem Valid.linear_exp (h : Valid b n) (hx : |x| = 1) {w : ℝ × ℝ} (hw : |w.1| ≤ 1) :
    1 - |w.1| ≤ (signalConstant x + 1) * rewardWidth b n * Real.exp (level x b n w / 4) := by
  have hp := abs_pos.mp (zero_lt_one.trans_eq hx.symm)
  have he := h.signal_exp (w := w) hx.le hp hw
  have hl := abs_sub_abs_le_abs_sub x w.1
  rw [hx,abs_sub_comm] at hl
  have hu := Real.one_le_exp_iff.mpr (div_nonneg (h.level_nonneg x w) (by norm_num : (0:ℝ) ≤ 4))
  rw [← mul_le_mul_iff_right₀ h.reward_pos]
  linarith only [he,sq_nonneg (|w.1-x| - rewardWidth b n),sq_abs (w.1-x),
    mul_le_mul_of_nonneg_left hl h.reward_pos.le,
    mul_le_mul_of_nonneg_left hu (sq_nonneg (rewardWidth b n)),
    mul_nonneg h.reward_pos.le (sub_nonneg.mpr hw)]

theorem endpoint_loss (hf : SignalMass μ f x k) (hg : EndpointCost g)
    (hx : |x| = 1) (hb : b ∈ Icc 0 (1 / 2)) :
    LossBounds (μ.prod ν) (discrepancy f x b) (strip f x b)
      (fun w => 1 - g (f w.1)) (rewardWidth b) := by
  obtain ⟨c,hc,hl⟩ := hg.lower
  obtain ⟨C,hC,hu⟩ := hg.upper
  have hh : ∀ᵐ w ∂μ.prod ν, |f w.1| ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hf.bounded
  have he (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ 1 - g z :=
    (mul_nonneg hc.le (sub_nonneg.mpr hz)).trans (hl z hz)
  have hp := signalConstant_pos (abs_pos.mp (zero_lt_one.trans_eq hx.symm))
  refine ⟨?_,hh.mono fun w hw => he _ hw, (eventually_valid hb).mono fun _ h => h.reward_pos,
    ⟨c/4,by positivity,?_⟩,⟨C*(signalConstant x + 1),by positivity,?_⟩⟩
  · refine (integrable_const C).mono' (measurable_const.sub
      (hg.continuous.measurable.comp (hf.measurable.comp measurable_fst))).aestronglyMeasurable ?_
    filter_upwards [hh] with w hw
    rw [Real.norm_of_nonneg (he _ hw)]
    exact (hu _ hw).trans (mul_le_of_le_one_right hC.le (by linarith [abs_nonneg (f w.1)]))
  · filter_upwards [eventually_valid hb,
      (rewardWidth_zero hb).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n h hs
    filter_upwards [ae_restrict_mem (measurable_strip hf.measurable x b n),
      ae_restrict_of_ae hh] with w hw hw'
    rw [div_mul_eq_mul_div,mul_div_assoc]
    exact (mul_le_mul_of_nonneg_left
      (h.strip_inward hx hw (by linarith only [show rewardWidth b n < 1/2 from hs])) hc.le).trans
      (hl _ hw')
  filter_upwards [eventually_valid hb] with n h
  filter_upwards [hh] with w hw
  rw [abs_of_nonneg (he _ hw),mul_assoc C, mul_assoc C]
  exact (hu _ hw).trans (mul_le_mul_of_nonneg_left
    (h.linear_exp (w := (f w.1,w.2)) hx hw) hC.le)

structure ResidualRate (x b : ℝ) (r : ℕ → ℝ) (Y : Weight) : Prop where
  log : HasLogRate (truth (path x b)) (fun n a => 1 - Y n a) r
  mean : (fun n => (truth (path x b) n).expect (fun a => 1 - Y n a)) =Θ[atTop] r

theorem endpoint_rate (hf : SignalMass μ f x k) (hν : SpeedMass ν b q M)
    (hg : EndpointCost g) (hx : |x| = 1) (hb : b ∈ Icc 0 (1 / 2)) :
    ResidualRate x b (rewardWidth b) (report (μ.prod ν) (curve f) (fun w => g (f w.1))) := by
  have h := local_rates hf hν hx.le (abs_pos.mp (zero_lt_one.trans_eq hx.symm)) hb
  obtain ⟨hl,hm⟩ := h.complement (g := fun w => g (f w.1)) (endpoint_loss hf hg hx hb)
  exact ⟨hl,hm⟩

theorem boundary_decisions {η : Measure ℝ} [IsProbabilityMeasure η] (hη : SpeedMass η b q M)
    (hx : |x| = 1) (hb : b ∈ Icc 0 (1 / 2)) :
    ResidualRate x b (rewardWidth b) (fullDirect η) ∧
      ResidualRate x b (rewardWidth b) (fullLatent η) := by
  have : IsFiniteMeasure cube := isFiniteMeasure_restrict.mpr box_finite
  have he : fullLatent η = report (cube.prod η) (curve productSignal)
      (fun w => ProductDecision.cost (productSignal w.1)) :=
    funext fun _ => funext fun a => latent_report a
  have hd : fullDirect η = report (flat.prod η) (curve id) (fun w => (id w.1)^2) := rfl
  rw [he, hd]
  have h₁ := endpoint_rate (direct_mass hx.le) hη square_endpoint hx hb
  have h₂ := endpoint_rate (latent_mass hx.le (abs_pos.mp (zero_lt_one.trans_eq hx.symm)))
    hη product_endpoint hx hb
  exact ⟨h₁, h₂⟩

end Rati.SLT.DiscountProbe.Ages.SpeedBand
