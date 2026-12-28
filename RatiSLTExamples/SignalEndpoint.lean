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

private theorem linear_of_square {r L K z : ℝ}
    (hx : |x| = 1) (hw : |z| ≤ 1) (hr : 0 < r) (hL : 1 ≤ L)
    (he : (z - x) ^ 2 ≤ K * r ^ 2 * L) : 1 - |z| ≤ (K+1) * r * L := by
  have hl := abs_sub_abs_le_abs_sub x z
  rw [hx,abs_sub_comm] at hl
  rw [← mul_le_mul_iff_right₀ hr]
  linarith only [he,sq_nonneg (|z-x| - r),sq_abs (z-x),
    mul_le_mul_of_nonneg_left hl hr.le,
    mul_le_mul_of_nonneg_left hL (sq_nonneg r),mul_nonneg hr.le (sub_nonneg.mpr hw)]

theorem Valid.linear_exp (h : Valid b n) (hx : |x| = 1) {w : ℝ × ℝ} (hw : |w.1| ≤ 1) :
    1 - |w.1| ≤ (signalConstant x + 1) * rewardWidth b n * Real.exp (level x b n w / 4) :=
  linear_of_square hx hw h.reward_pos
    (Real.one_le_exp_iff.mpr (div_nonneg (h.level_nonneg x w) (by norm_num)))
    (h.signal_exp (w := w) hx.le (abs_pos.mp (zero_lt_one.trans_eq hx.symm)) hw)

theorem endpoint_of_signal {S : ℕ → Set (U × ℝ)} {r : ℕ → ℝ}
    (hf : SignalMass μ f x k) (hg : EndpointCost g)
    (hx : |x| = 1) (hb : b ∈ Icc 0 (1 / 2))
    (hr : ∀ᶠ n in atTop, 0 < r n)
    (hs : LossBounds (μ.prod ν) (discrepancy f x b) S
      (signalLoss (fun w => f w.1) x) (fun n => r n ^ 2))
    (hi : ∃ d > (0 : ℝ), ∀ᶠ n in atTop, ∀ᵐ w ∂(μ.prod ν).restrict (S n),
      d * r n ≤ 1 - |f w.1|) :
    LossBounds (μ.prod ν) (discrepancy f x b) S (fun w => 1 - g (f w.1)) r := by
  obtain ⟨c,hc,hl⟩ := hg.lower
  obtain ⟨C,hC,hu⟩ := hg.upper
  obtain ⟨d,hd,hi⟩ := hi
  obtain ⟨K,hK,h₀⟩ := hs.upper
  have hh : ∀ᵐ w ∂μ.prod ν, |f w.1| ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hf.bounded
  have he (z : ℝ) (hz : |z| ≤ 1) : 0 ≤ 1 - g z :=
    (mul_nonneg hc.le (sub_nonneg.mpr hz)).trans (hl z hz)
  refine ⟨?_,hh.mono fun w hw => he _ hw, hr,
    ⟨c*d,mul_pos hc hd,?_⟩,⟨C*(K+1),by positivity,?_⟩⟩
  · refine (integrable_const C).mono' (measurable_const.sub
      (hg.continuous.measurable.comp (hf.measurable.comp measurable_fst))).aestronglyMeasurable ?_
    filter_upwards [hh] with w hw
    rw [Real.norm_of_nonneg (he _ hw)]
    exact (hu _ hw).trans (mul_le_of_le_one_right hC.le (by linarith [abs_nonneg (f w.1)]))
  · filter_upwards [hi] with n hn
    filter_upwards [hn,ae_restrict_of_ae hh] with w hw hw'
    rw [mul_assoc]
    exact (mul_le_mul_of_nonneg_left hw hc.le).trans (hl _ hw')
  filter_upwards [eventually_valid hb,hr,h₀] with n h hn he'
  filter_upwards [hh,he'] with w hw ht
  rw [abs_of_nonneg (he _ hw),mul_assoc C, mul_assoc C]
  rw [signalLoss,abs_of_nonneg (sq_nonneg _)] at ht
  have hp : 1 ≤ detectMoment (discrepancy f x b n) w :=
    Real.one_le_exp_iff.mpr (div_nonneg (h.level_nonneg _ _) (by norm_num))
  exact (hu _ hw).trans (mul_le_mul_of_nonneg_left
    (linear_of_square hx hw hn hp ht) hC.le)

theorem endpoint_loss (hf : SignalMass μ f x k) (hg : EndpointCost g)
    (hx : |x| = 1) (hb : b ∈ Icc 0 (1 / 2)) :
    LossBounds (μ.prod ν) (discrepancy f x b) (strip f x b)
      (fun w => 1 - g (f w.1)) (rewardWidth b) := by
  refine endpoint_of_signal hf hg hx hb ((eventually_valid hb).mono fun _ h => h.reward_pos)
    (signal_loss_bounds hf hx.le (abs_pos.mp (zero_lt_one.trans_eq hx.symm)) hb)
    ⟨1/4,by norm_num,?_⟩
  filter_upwards [eventually_valid hb,
    (rewardWidth_zero hb).eventually (gt_mem_nhds (by norm_num : (0:ℝ) < 1/2))] with n h hs
  filter_upwards [ae_restrict_mem (measurable_strip hf.measurable x b n)] with w hw
  rw [div_mul_eq_mul_div,one_mul]
  exact h.strip_inward hx hw (by linarith only [show rewardWidth b n < 1/2 from hs])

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
