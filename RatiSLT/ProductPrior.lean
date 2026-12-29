/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardSupport

/-! # Marginalization of a shared uniform amplitude

The integrated likelihood used for reward learning is exactly the
reward marginal of the joint posterior on the square, including for
reward priors with atoms. The common volume constant cancels.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped ENNReal Topology

variable {μ : Measure ℝ} {F g : ℝ → ℝ}

abbrev rewardSquare := unitInterval ×ˢ unitInterval

def jointPrior (μ : Measure ℝ) := μ.prod (volume : Measure ℝ)

theorem joint_finite (μ : Measure ℝ) [IsFiniteMeasure μ] : jointPrior μ rewardSquare ≠ ∞ := by
  rw [jointPrior, rewardSquare, Measure.prod_prod]
  exact ENNReal.mul_ne_top (measure_ne_top _ _) measure_Icc_lt_top.ne

theorem joint_pos (hμ : μ unitInterval ≠ 0) : 0 < jointPrior μ rewardSquare := by
  rw [jointPrior, rewardSquare, Measure.prod_prod]
  exact ENNReal.mul_pos hμ (by norm_num [unitInterval, Real.volume_Icc])

theorem reward_signal_mem (w : ℝ × ℝ) (hw : w ∈ rewardSquare) : |w.1 * w.2| ≤ 1 := by
  rw [abs_mul]
  exact (mul_le_of_le_one_right (abs_nonneg _) (abs_le.mpr hw.2)).trans (abs_le.mpr hw.1)

theorem posterior_slice (μ : Measure ℝ) [IsFiniteMeasure μ] (hg : Continuous g)
    (hc : Continuous F) :
    posteriorMean (jointPrior μ) rewardSquare (fun w => g w.1) (fun w => F (w.1 * w.2)) =
      posteriorMean μ unitInterval g (slice F) := by
  have hf : Continuous (fun w : ℝ × ℝ => F (w.1 * w.2)) := by fun_prop
  have hu : Continuous (fun w : ℝ × ℝ => g w.1 * F (w.1 * w.2)) := by fun_prop
  have hs : IsCompact rewardSquare := isCompact_Icc.prod isCompact_Icc
  rw [posteriorMean, jointPrior, setIntegral_prod _
    (hu.continuousOn.integrableOn_compact hs), setIntegral_prod _
    (hf.continuousOn.integrableOn_compact hs)]
  simp only [integral_const_mul, posteriorMean, slice]

theorem posterior_joint_const (μ : Measure ℝ) [IsFiniteMeasure μ] (hg : Continuous g) :
    posteriorMean (jointPrior μ) rewardSquare (fun w => g w.1) 1 =
      posteriorMean μ unitInterval g 1 := by
  have he : slice (fun _ => 1) = fun _ => (2 : ℝ) := by
    ext x
    norm_num [slice, Real.volume_real_Icc]
  have hh := posterior_slice μ hg (continuous_const (y := (1 : ℝ)))
  rw [he] at hh
  refine hh.trans ?_
  simpa only [Pi.one_apply, mul_one] using
    (posteriorMean_scale (μ := μ) (S := unitInterval) (F := 1) (g := g)
      (by norm_num : (2 : ℝ) ≠ 0))

variable [IsFiniteMeasure μ]

theorem OffZero.prior_positive (ho : OffZero μ) : 0 < priorCost μ 1 := by
  refine div_pos ?_ (prior_mass_pos ho.mass continuous_one (fun _ => zero_lt_one))
  simpa only [Pi.one_apply, mul_one] using ho.sq_pos

theorem prior_zero_iff : priorCost μ 1 = 0 ↔ ¬OffZero μ :=
  ⟨fun he ho => ho.prior_positive.ne' he, fun ho => priorCost_point ho _⟩

end Rati.SLT.ProductModel
