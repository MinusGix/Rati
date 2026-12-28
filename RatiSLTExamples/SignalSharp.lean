/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalLossBounds

/-!
# Evidence and sharp empirical posterior rates at nonzero signals
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Rati.Learning Asymptotics MeasureTheory Set Filter BinaryEvidence
open scoped Topology

variable {U : Type*} [MeasurableSpace U]

def discrepancy (f : U → ℝ) (x b : ℝ) (n : ℕ) (w : U × ℝ) :=
  level x b n (f w.1,w.2)

def signalMSE (μ : Measure U) (f : U → ℝ) (ν : Measure ℝ) (x : ℝ) :=
  report (μ.prod ν) (curve f) (signalLoss (fun w : U × ℝ => f w.1) x)

def speedMSE (μ : Measure U) (f : U → ℝ) (ν : Measure ℝ) (b : ℝ) :=
  report (μ.prod ν) (curve f) (speedLoss Prod.snd b)

/-- Simultaneous rates for evidence, squared signal error, and clipped
squared speed error. Expectations are over independent action records. -/
structure SharpRates (μ : Measure U) (f : U → ℝ) (ν : Measure ℝ) (x b : ℝ)
    (r R S : ℕ → ℝ) : Prop where
  evidence : HasLogRate (truth (path x b)) (evidenceAt (μ.prod ν) (path x b) (curve f)) r
  signal : HasLogRate (truth (path x b)) (signalMSE μ f ν x) (fun n => R n ^ 2)
  speed : HasLogRate (truth (path x b)) (speedMSE μ f ν b) (fun n => S n ^ 2)
  signal_mean : (fun n => (truth (path x b) n).expect (signalMSE μ f ν x n)) =Θ[atTop]
    (fun n => R n ^ 2)
  speed_mean : (fun n => (truth (path x b) n).expect (speedMSE μ f ν b n)) =Θ[atTop]
    (fun n => S n ^ 2)

abbrev SharpAt (μ : Measure U) (f : U → ℝ) (ν : Measure ℝ) (x b : ℝ) (r : ℕ → ℝ) :=
  SharpRates μ f ν x b r (rewardWidth b) (speedWidth b)

variable {μ : Measure U} [IsFiniteMeasure μ] {ν : Measure ℝ} [IsFiniteMeasure ν]
  {x b : ℝ} {k q : ℕ} {M : ℝ → ℝ} {f : U → ℝ}
  (hf : SignalMass μ f x k) (hν : SpeedMass ν b q M)
  (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))

include hf hx hx' hb

theorem signal_loss_bounds :
    LossBounds (μ.prod ν) (discrepancy f x b) (strip f x b)
      (signalLoss (fun w => f w.1) x) (fun n => rewardWidth b n ^ 2) := by
  have hu : ∀ᵐ w ∂μ.prod ν, |f w.1| ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hf.bounded
  have hm := hf.measurable
  refine ⟨?_,Eventually.of_forall fun _ => sq_nonneg _,
    (eventually_valid hb).mono fun _ h => sq_pos_of_pos h.reward_pos,
    ⟨(|x|/4)^2,sq_pos_of_pos (div_pos (abs_pos.mpr hx') (by norm_num)),?_⟩,
    ⟨signalConstant x,signalConstant_pos hx',?_⟩⟩
  · have hi : Measurable (signalLoss (fun w : U × ℝ => f w.1) x) :=
      ((hm.comp measurable_fst).sub measurable_const).pow_const 2
    refine (integrable_const (4 : ℝ)).mono' hi.aestronglyMeasurable ?_
    filter_upwards [hu] with w hw
    rw [Real.norm_eq_abs]
    exact signalLoss_le hx hw
  · filter_upwards [eventually_valid hb,
      (rewardWidth_zero hb).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n h he
    filter_upwards [ae_restrict_mem (measurable_strip hm x b n)] with w hw
    exact (h.strip_losses hw (by linarith only [show rewardWidth b n < 1 / 2 from he])).1
  filter_upwards [eventually_valid hb] with n h
  filter_upwards [hu] with w hw
  rw [signalLoss, abs_of_nonneg (sq_nonneg _)]
  exact h.signal_exp (w := (f w.1,w.2)) hx hx' hw

theorem speed_loss_bounds :
    LossBounds (μ.prod ν) (discrepancy f x b) (strip f x b)
      (speedLoss Prod.snd b) (fun n => speedWidth b n ^ 2) := by
  have hu : ∀ᵐ w ∂μ.prod ν, |f w.1| ≤ 1 := Measure.quasiMeasurePreserving_fst.ae hf.bounded
  refine ⟨?_,Eventually.of_forall fun _ => le_min zero_le_one (sq_nonneg _),
    (eventually_valid hb).mono fun _ h => sq_pos_of_pos h.speed_pos,
    ⟨1,zero_lt_one,?_⟩,⟨speedConstant x,speedConstant_pos hx',?_⟩⟩
  · refine (integrable_const (4 : ℝ)).mono' (by unfold speedLoss; fun_prop)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    exact speedLoss_le _ _ _
  · filter_upwards [eventually_valid hb,
      (rewardWidth_zero hb).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n h he
    filter_upwards [ae_restrict_mem (measurable_strip hf.measurable x b n)] with w hw
    rw [one_mul]
    exact (h.strip_losses hw (by linarith only [show rewardWidth b n < 1 / 2 from he])).2
  filter_upwards [eventually_valid hb] with n h
  filter_upwards [hu] with w hw
  rw [speedLoss,abs_of_nonneg (le_min zero_le_one (sq_nonneg _))]
  exact h.speed_exp (w := (f w.1,w.2)) hx hx' hw

include hν

theorem local_rates :
    LocalRates (μ.prod ν) (path x b) (curve f) (pair b) (fun n => 10 * info b n)
      (discrepancy f x b) (strip f x b) (stripScale b k M) := by
  obtain ⟨a,ha,hl⟩ := strip_volume hf hν hx hx' hb
  obtain ⟨B,hB,hu⟩ := level_volume hf hν.toSpeedEnvelope hx hx' hb
  refine LocalRates.of_volumes (prior_detection hf hν.toSpeedEnvelope hx hx' hb)
    (hν.scale_pos hb _) ha hB hl (C := 2 * (Real.exp 1 ^ 2 * 10) + 2 * 1440) ?_ hu
  filter_upwards [eventually_valid hb,
    (rewardWidth_zero hb).eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))] with n h he
  filter_upwards [ae_restrict_mem (measurable_strip hf.measurable x b n)] with w hw
  exact h.strip_distance hx (by linarith only [show rewardWidth b n < 1 / 2 from he]) hw

theorem sharp_rates : SharpAt μ f ν x b (stripScale b k M) := by
  have h := local_rates hf hν hx hx' hb
  obtain ⟨hr,hr'⟩ := h.risk (signal_loss_bounds hf hx hx' hb)
  obtain ⟨hs,hs'⟩ := h.risk (speed_loss_bounds hf hx hx' hb)
  exact ⟨h.evidence,hr,hs,hr',hs'⟩

end Rati.SLT.DiscountProbe.Ages.SpeedBand
