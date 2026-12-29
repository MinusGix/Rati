/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalVisits
import RatiSLT.SignalCounts
import Rati.Learning.ClockWindows

/-! # Long runs at every standardized Fisher score

Use the square root of the one-step Fisher information as a
comparison probe. The resulting path support describes the score
in the coordinates of the posterior, including when the probe sizes
do not tend to zero.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open ProductModel ProductModel.Edge ScaleIdentity
variable {μ ν : Measure ℝ} {f g : ℝ → ℝ} {p c : ℝ}
open Fisher Tube
variable {w : ℕ → ℝ}

def fisherPlan (H : ProbePlan) (u : ℝ) : ProbePlan where
  pick i a := H.pick i a / cosh (H.pick i a * u)

theorem fisherPlan_le (H : ProbePlan) (u : ℝ) (i : ℕ) (a : Row i) :
    |(H.fisherPlan u).pick i a| ≤ |H.pick i a| := by
  rw [fisherPlan, abs_div, abs_of_pos (cosh_pos _)]
  exact div_le_self (abs_nonneg _) (one_le_cosh _)

theorem Bounded.fisher_comparison (hb : H.Bounded) (hu : |u| ≤ 1) :
    ContrastClock H (H.fisherPlan u) (cosh 1) := by
  refine ⟨fun i a => (H.fisherPlan_le u i a).trans (hb i a), one_le_cosh _,
    H.fisherPlan_le u, fun i a => ?_⟩
  have hs : |H.pick i a * u| ≤ |(1 : ℝ)| := by
    rw [abs_mul, abs_one]
    exact (mul_le_of_le_one_right (abs_nonneg _) hu).trans (hb i a)
  rw [fisherPlan, abs_div, abs_of_pos (cosh_pos _)]
  exact le_trans (mul_div_cancel₀ _ (cosh_pos _).ne').symm.le
    (mul_le_mul_of_nonneg_right (cosh_le_cosh.mpr hs) (by positivity))

theorem fisherPlan_time (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) (i : ℕ) :
    (H.fisherPlan u).timePath X i ω = 2 + information (H.designs X ω i) u := by
  induction i with
  | zero => simp [timePath, clock, info, strength, information]
  | succ n ih =>
    rw [time_succ, ih, information_step, fisherPlan, tanh_sech, div_pow, div_eq_mul_inv, add_assoc]

theorem SignalPath.information_clock (h : H.SignalPath u X ω) (hu : |u| ≤ 1) :
    Clock (fun n => (H.fisherPlan u).timePath X n ω) := by
  let J := H.fisherPlan u
  have hb := (h.bounded.fisher_comparison hu).bounded
  refine ⟨fun n => zero_lt_two.trans_le (J.time_ge X n ω), J.time_mono X ω,
    fun n => ?_, ?_⟩
  · rw [time_succ]
    exact add_le_add le_rfl (hb.step _)
  simpa only [fisherPlan_time] using
    tendsto_atTop_add_const_left _ 2 (h.information_top hu)

theorem SignalPath.score_information (h : H.SignalPath u X ω) (hu : |u| ≤ 1) :
    Tendsto (fun n => H.scorePath u X n ω / information (H.designs X ω n) u)
      atTop (𝓝 0) := by
  have ht := (h.upper.sublinear h.grow).abs.div_const curvature
  rw [abs_zero, zero_div] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h.information_ge hu] with i hi
  have hp := h.clock.pos i
  have hk := curvature_pos
  rw [Real.norm_eq_abs, abs_div, abs_div, abs_of_pos ((mul_pos hk hp).trans_le hi),
    abs_of_pos hp, div_div, mul_comm _ curvature]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (by positivity) hi

theorem SignalPath.correct_offset (h : H.SignalPath u X ω) (hu : |u| ≤ 1) :
    Tendsto (fun i => H.fisherScore u X ω i -
      H.scorePath u X i ω / √((H.fisherPlan u).timePath X i ω)) atTop (𝓝 0) := by
  simp only [fisherPlan_time]
  exact remove_offset (h.information_top hu) (h.score_information hu)

structure SupportedSignal (H : ProbePlan) (u : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) : Prop
    extends H.StableSignal u X ω where
  paths : Tube.Universal (fun n => H.scorePath u X n ω)
    (fun n => (H.fisherPlan u).timePath X n ω)

theorem Follows.ae_supported_signal [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1) :
    ∀ᵐ ω ∂P, H.Growing X ω → H.SupportedSignal u X ω := by
  filter_upwards [hx.ae_stable_signal hb hu, hx.ae_contrast_support hb hu
    (hb.fisher_comparison hu)] with ω h hs ht
  exact ⟨h ht, hs ((h ht).information_clock hu).grow⟩

namespace SupportedSignal
variable (h : H.SupportedSignal u X ω)
include h

theorem fisher_windows (z : ℝ) :
    Windows (H.fisherScore u X ω) (fun i => (H.fisherPlan u).timePath X i ω) z :=
  (h.paths.windows (h.information_clock h.valid) z).congr
    (h.information_clock h.valid) (h.correct_offset h.valid)

theorem windows (z : ℝ) :
    Windows (H.fisherScore u X ω) (fun i => H.timePath X i ω) z := by
  refine (h.fisher_windows z).change_clock (fun i => ?_)
    ((h.bounded.fisher_comparison h.valid).time_le X · ω) (pow_pos (cosh_pos _) 2)
  rw [fisherPlan_time]
  exact add_le_add le_rfl (information_le_strength (H.designs X ω i) u)

end SupportedSignal
end Rati.SLT.DiscountProbe.ProbePlan
