/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import SLT.VolumeScaling.Laplace.Asymptotic

/-!
# Decision-relevant singular learning

The expected cost of one action is a ratio of partition functions. Weighting
the prior by that cost can change either sublevel exponent, even for a smooth
cost. In particular, no positive lower bound on the cost is required.
-/

namespace Rati.SLT

open SingularLearningTheory MeasureTheory Filter Asymptotics
open scoped ENNReal

noncomputable section

variable {W : Type*} [MeasurableSpace W] {μ ν : Measure W} {S : Set W} {K g F : W → ℝ}
  {l m l' m' : ℝ}

/-- The partition function of the loss `K` at inverse temperature `s`. -/
def laplaceIntegral (μ : Measure W) (S : Set W) (K : W → ℝ) (s : ℝ) : ℝ :=
  ∫ w in S, Real.exp (-(s * K w)) ∂μ

/-- The unnormalized prior for a nonnegative cost. Its mass can vanish on
the entire optimal set. -/
def weightedPrior (μ : Measure W) (g : W → ℝ) : Measure W :=
  μ.withDensity fun w => ENNReal.ofReal (g w)

/-- An unnormalized nonnegative likelihood suffices. -/
def posteriorMean (μ : Measure W) (S : Set W) (g F : W → ℝ) : ℝ :=
  (∫ w in S, g w * F w ∂μ) / (∫ w in S, F w ∂μ)

theorem posteriorMean_eq_ratio (hS : MeasurableSet S) (hg : Measurable g)
    (hg₀ : ∀ w ∈ S, 0 ≤ g w) :
    posteriorMean μ S g F =
      (∫ w in S, F w ∂weightedPrior μ g) / (∫ w in S, F w ∂μ) := by
  unfold posteriorMean weightedPrior
  rw [setIntegral_withDensity_eq_setIntegral_toReal_smul (s := S)
    (f := fun w => ENNReal.ofReal (g w)) hg.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hS]
  congr 1
  apply setIntegral_congr_fun hS
  intro w hw
  simp only [ENNReal.toReal_ofReal (hg₀ w hw), smul_eq_mul]

/-- A common positive factor in the likelihood cancels. -/
theorem posteriorMean_scale {c : ℝ} (hc : c ≠ 0) :
    posteriorMean μ S g (fun w => c * F w) = posteriorMean μ S g F := by
  unfold posteriorMean
  simp_rw [mul_left_comm (g _) c, integral_const_mul, mul_div_mul_left _ _ hc]

/-- Mean cost under the Gibbs posterior. `s = n` for a sample average loss. -/
def gibbsCost (μ : Measure W) (S : Set W) (g K : W → ℝ) (s : ℝ) : ℝ :=
  (∫ w in S, g w * Real.exp (-(s * K w)) ∂μ) / laplaceIntegral μ S K s

theorem gibbsCost_eq_ratio (hS : MeasurableSet S) (hg : Measurable g)
    (hg₀ : ∀ w ∈ S, 0 ≤ g w) (K : W → ℝ) (s : ℝ) :
    gibbsCost μ S g K s =
      laplaceIntegral (weightedPrior μ g) S K s / laplaceIntegral μ S K s := by
  exact posteriorMean_eq_ratio hS hg hg₀

/-- The two exponent differences determine the order of the ratio. -/
theorem laplaceRatio_rate
    (h : HasLLCExponentsOn μ S K l m) (h' : HasLLCExponentsOn ν S K l' m')
    (hS : MeasurableSet S) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hf : μ S ≠ ⊤) (hf' : ν S ≠ ⊤) :
    (fun s => laplaceIntegral ν S K s / laplaceIntegral μ S K s) =Θ[atTop]
      fun s : ℝ => s ^ (l - l') * Real.log s ^ (m' - m) := by
  have hν := h'.laplace_isTheta hK.aemeasurable ((ae_restrict_mem hS).mono h₀) hf'
  have hμ := h.laplace_isTheta hK.aemeasurable ((ae_restrict_mem hS).mono h₀) hf
  refine (hν.div hμ).trans_eventuallyEq ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with s hs
  simp only [laplaceScale]
  rw [mul_div_mul_comm, ← Real.rpow_sub (by linarith : 0 < s),
    ← Real.rpow_sub (Real.log_pos hs)]
  ring_nf

/-- Deterministic decision rate for an arbitrary measurable cost with finite
prior integral. Both exponent pairs are for the same loss and parameter set. -/
theorem gibbsCost_rate
    (h : HasLLCExponentsOn μ S K l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S K l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hf : μ S ≠ ⊤)
    (hf' : weightedPrior μ g S ≠ ⊤) :
    gibbsCost μ S g K =Θ[atTop] fun s : ℝ => s ^ (l - l') * Real.log s ^ (m' - m) := by
  rw [funext (gibbsCost_eq_ratio hS hg hg₀ K (μ := μ))]
  exact laplaceRatio_rate h h' hS hK h₀ hf hf'

end

end Rati.SLT
