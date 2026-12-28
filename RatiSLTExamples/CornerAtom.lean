/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CornerModels

/-!
# Exact speed information and an atom at the speed floor

The local mass at the exact speed dominates the evidence. At a
maximal signal the same evidence and reward rates hold with an
arbitrary additional prior on faster speeds.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open MeasureTheory Filter Set ProbeRates BinaryEvidence
open scoped Topology ENNReal

variable {U : Type*} [MeasurableSpace U] {μ : Measure U} [IsFiniteMeasure μ]
  {ν : Measure ℝ} [IsProbabilityMeasure ν] {x b : ℝ} {k : ℕ} {f : U → ℝ}

def exactSlice (f : U → ℝ) (x b : ℝ) (n : ℕ) :=
  insideSignal f x b n ×ˢ {b}

theorem exact_region (hf : Measurable f) (x : ℝ) (hb : b ∈ Icc 0 (1 / 2)) :
    inwardRegion f x b (exactSlice f x b) := by
  filter_upwards [eventually_valid hb] with n h
  refine ⟨(measurableSet_le (hf.sub measurable_const).abs measurable_const).prod
    (measurableSet_singleton b), fun w hw => ⟨hw.1,?_⟩⟩
  rw [show w.2 = b from hw.2]
  exact ⟨le_rfl,le_add_of_nonneg_right (mul_nonneg (by norm_num) h.corner_pos.le)⟩

theorem envelope_const (ha : ∀ᵐ α ∂ν, 0 ≤ α) (b : ℝ) :
    SpeedEnvelope ν b 0 (fun _ => 1) := by
  refine ⟨ha,Eventually.of_forall fun _ => by simp,⟨1,zero_lt_one,?_⟩⟩
  filter_upwards with r s _
  simp

theorem signal_atom (hf : SignalMass μ f x k)
    (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))
    (hs : ∀ᵐ α ∂ν, constrained x b α) (hp : 0 < ν {b}) :
    SignalAtNoise μ f ν x b (cornerScale b k (fun _ => 1)) := by
  have ha : ∀ᵐ α ∂ν, 0 ≤ α := hs.mono fun _ h =>
    hb.1.trans (h.elim (fun he => he.symm.le) fun h' => h'.2)
  have ht := exact_region hf.measurable x hb
  refine signal_at_noise hf hx hx' hb hs ht
    (constrained_local hf (envelope_const ha _) hx hx' hb hs ht ?_)
  have hm : 0 < ν.real {b} := ENNReal.toReal_pos hp.ne' (measure_ne_top ν _)
  obtain ⟨c,hc,hl⟩ := inside_volume hf hx hx' hb
  refine ⟨c * ν.real {b},mul_pos hc hm,?_⟩
  filter_upwards [hl] with n hn
  rw [exactSlice,measureReal_prod_prod]
  exact le_trans (le_of_eq (by unfold cornerScale; ring))
    (mul_le_mul_of_nonneg_right hn hm.le)

theorem both_atom (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2))
    (hs : ∀ᵐ α ∂ν, constrained x b α) (hp : 0 < ν {b}) :
    BothAtNoise ν x b (fun _ => 1) := by
  have : IsFiniteMeasure cube := isFiniteMeasure_restrict.mpr box_finite
  exact ⟨signal_atom (direct_mass hx) hx hx' hb hs hp,
    signal_atom (latent_mass hx hx') hx hx' hb hs hp⟩

theorem known_speed (hx : |x| ≤ 1) (hx' : x ≠ 0) (hb : b ∈ Icc 0 (1 / 2)) :
    BothAtNoise (Measure.dirac b) x b (fun _ => 1) := by
  refine both_atom hx hx' hb ?_ (by simp)
  simp [constrained]

theorem floor_atom (hx : |x| = 1) (hb : b ∈ Icc 0 (1 / 2))
    (ha : ∀ᵐ α ∂ν, b ≤ α) (hp : 0 < ν {b}) :
    BothAtNoise ν x b (fun _ => 1) :=
  both_atom hx.le (abs_pos.mp (zero_lt_one.trans_eq hx.symm)) hb
    (ha.mono fun _ h => Or.inr ⟨hx,h⟩) hp

theorem speed_error_known (hf : Measurable f) (b : ℝ) (n : ℕ) (a : Row n) :
    speedMSE μ f (Measure.dirac b) b n a = 0 := by
  rw [speedMSE,report,posteriorMean,setIntegral_univ]
  have hv : Measurable (curve f) := sequence_measurable (hf.comp measurable_fst) measurable_snd
  have hi : Integrable (speedLoss Prod.snd b) (μ.prod (Measure.dirac b)) := by
    refine (integrable_const (4 : ℝ)).mono' (by unfold speedLoss; fun_prop)
      (Eventually.of_forall fun w => ?_)
    rw [Real.norm_eq_abs]
    exact speedLoss_le _ _ _
  rw [integral_prod _ (weighted_integrable hv hi n a)]
  simp [speedLoss]

end Rati.SLT.DiscountProbe.Ages.SpeedBand
