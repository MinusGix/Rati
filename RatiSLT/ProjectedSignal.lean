/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.JointSupport
import RatiSLT.SignalTracking

/-! # Recovery of the closest feasible signal

The reward posterior need not converge. Its product with the hidden
amplitude still concentrates at the projection of the truth onto the
signal interval. This holds pathwise and includes misspecification.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity DiscountProbe
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g : ℝ → ℝ} {a b c x y u l r t ε : ℝ}
  {L : ℕ → ℝ → ℝ} {n : ℕ}

def projectedSignal (μ : Measure ℝ) (u : ℝ) :=
  max (-(priorRadius μ)) (min (priorRadius μ) u)

theorem projected_mem (hμ : μ unitInterval ≠ 0) (u : ℝ) :
    |projectedSignal μ u| ≤ priorRadius μ :=
  abs_le.mpr ⟨le_max_left _ _,
    max_le (neg_le_self (priorRadius_mem hμ).1) (min_le_left _ _)⟩

theorem projected_eq (hu : |u| ≤ priorRadius μ) : projectedSignal μ u = u := by
  rw [projectedSignal, min_eq_right (abs_le.mp hu).2, max_eq_right (abs_le.mp hu).1]

variable [IsFiniteMeasure μ]
variable {N : ℕ → ℕ} {D : (n : ℕ) → Fin (N n) → ℝ} {A : (n : ℕ) → Fin (N n) → Bool}

theorem signal_mem_radius (hμ : μ unitInterval ≠ 0) {w : ℝ × ℝ}
    (hw : w ∈ (jointRestricted μ).support) :
    |jointSignal w| ≤ priorRadius μ := by
  apply abs_le.mpr
  rw [← mem_Icc, ← feasible_signals hμ]
  exact mem_image_of_mem _ hw

theorem joint_interval (hμ : μ unitInterval ≠ 0) :
    SignalInterval (jointPrior μ) rewardSquare jointSignal (priorRadius μ) :=
  ⟨priorRadius_mem hμ, joint_finite μ, (joint_pos hμ).ne', continuous_jointSignal.measurable,
    (show ∀ᵐ w ∂jointRestricted μ, w ∈ (jointRestricted μ).support from Measure.support_mem_ae).mono
      (fun _ => signal_mem_radius hμ), fun _ => local_signal_mass hμ⟩

omit [IsFiniteMeasure μ] in
theorem fit_projection (hμ : μ unitInterval ≠ 0)
    (hd : ∀ n i, |D n i| ≤ 1) (hu : |u| ≤ 1)
    (hB : Tendsto (fun n => strength (D n)) atTop atTop)
    (hx : Tendsto (fun n => score (D n) u (A n) / strength (D n)) atTop (𝓝 0)) :
    Tendsto (fun n => empiricalFit (D n) (A n) (priorRadius μ) - projectedSignal μ u)
      atTop (𝓝 0) := by
  have hp := priorRadius_mem hμ
  have hl : -(priorRadius μ) < projectedSignal μ u → projectedSignal μ u ≤ u := by
    intro h
    unfold projectedSignal at *
    rw [max_eq_right (lt_of_not_ge (fun hh => h.ne (max_eq_left hh).symm)).le]
    exact min_le_right _ _
  have hr : projectedSignal μ u < priorRadius μ → u ≤ projectedSignal μ u := by
    intro h
    have hh : u < priorRadius μ := lt_of_not_ge fun hh => h.not_ge
      ((min_eq_left hh).ge.trans (le_max_right _ _))
    exact (min_eq_right hh.le).ge.trans (le_max_right _ _)
  have ht := hx.abs.div_const (2 * curvature)
  rw [abs_zero, zero_div] at ht
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [hB.eventually (eventually_gt_atTop 0)] with n hn
  have hh := (empiricalFit_spec (D n) (A n) hp.1).score_control (hd n) hp.2 hu
    (projected_mem hμ u) hl hr
  rw [Real.norm_eq_abs, abs_div, abs_of_pos hn, div_div]
  exact (le_div_iff₀ (mul_pos hn (mul_pos zero_lt_two curvature_pos))).mpr (by linarith only [hh])

/-- Posterior mean absolute error about the best attainable signal tends to zero. -/
theorem projection_recovers (hμ : μ unitInterval ≠ 0)
    (hd : ∀ n i, |D n i| ≤ 1) (hu : |u| ≤ 1)
    (hB : Tendsto (fun n => strength (D n)) atTop atTop)
    (hx : Tendsto (fun n => score (D n) u (A n) / strength (D n)) atTop (𝓝 0)) :
    Tendsto (fun n => designCost (jointPrior μ) rewardSquare
      (fun w => |jointSignal w - projectedSignal μ u|) jointSignal (D n) (A n))
      atTop (𝓝 0) :=
  (joint_interval hμ).tracks hd (fun _ => (projected_mem hμ _).trans (priorRadius_mem hμ).2)
    hB (fit_projection hμ hd hu hB hx)

end Rati.SLT.ProductModel
