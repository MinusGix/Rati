/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeFiber
import RatiSLT.BalancedPreference
import RatiSLT.TransferSign

/-! # Global imbalance and its cancellation on one adaptive history

All payoffs and priors use the same full-measure event. The probes
may depend on the record, and their squared strengths need only
have divergent sum on the path in question.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
open Rati.Learning.Occupation Real
variable {k : ℕ}
open ProductModel ScaleIdentity Local
variable {g w v : ℝ → ℝ} {m : ℕ}

def directReward (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (w g : ℝ → ℝ) (i : ℕ) :=
  rewardMean w (H.signalLikelihood X i ω) g

def latentReward (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (w g : ℝ → ℝ) (i : ℕ) :=
  rewardMean w (slice (H.signalLikelihood X i ω)) g

def cancelledScale (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (m : ℕ) (i : ℕ) :=
  Real.log (H.timePath X i ω) * H.timePath X i ω ^ (m + 1) /
    evenNormal (m + 1) (H.standardized X i ω)

namespace Typical
variable (ht : H.Typical X ω)
include ht

theorem direct_payoff (hw : Continuous w) (hw₀ : 0 < w 0) (hg : Continuous g) :
    Tendsto (H.directReward X ω w g) atTop (𝓝 (g 0)) :=
  ht.approx.concentration.direct_reward hw hw₀ hg

theorem latent_payoff (hw : Continuous w) (hw₀ : 0 < w 0) (hg : Continuous g) :
    Tendsto (H.latentReward X ω w g) atTop (𝓝 (g 0)) :=
  ht.approx.concentration.latent_reward hw hw₀ hg

theorem direct_prior (hw : Continuous w) (hw₀ : 0 < w 0) (m : ℕ) :
    Tendsto (fun i => H.timePath X i ω ^ m * H.directReward X ω w (evenWeight m) i /
      evenNormal m (H.standardized X i ω)) atTop (𝓝 1) :=
  ht.approx.direct_even hw hw₀ m

theorem fiber_payoff (hw : Continuous w) (hw₀ : 0 < w 0) (hg : Continuous g)
    (hd : DifferentiableAt ℝ g 0) :
    Tendsto (fun i => Real.log (H.timePath X i ω) * (H.latentReward X ω w g i - g 0)) atTop
      (𝓝 (fiberCoefficient w g / w 0)) :=
  ht.approx.fiber hw hw₀ hg hd

theorem latent_imbalance (hw : Continuous w) (hw₀ : 0 < w 0) :
    Tendsto (fun i => Real.log (H.timePath X i ω) * H.latentValue X ω w i)
      atTop (𝓝 (imbalance w / w 0)) :=
  ht.approx.imbalance_value hw hw₀

theorem cancelled_payoff (hw : Continuous w) (hw₀ : 0 < w 0) (hg : Continuous g)
    (hd : DifferentiableAt ℝ g 0) (hz : fiberCoefficient w g = 0)
    (ho : OddOrder (centeredSlope w g) m v) :
    Tendsto (fun i => H.cancelledScale X ω m i * (H.latentReward X ω w g i - g 0))
      atTop (𝓝 (-(v 0) / w 0)) := by
  refine (ht.approx.fiber_cancelled hw hw₀ hg hd hz ho).congr fun i => ?_
  rw [cancelledScale, div_mul_eq_mul_div]
  rfl

theorem balanced_value (hw : Continuous w) (hw₀ : 0 < w 0) (hd : DifferentiableAt ℝ w 0)
    (hz : imbalance w = 0) :
    Tendsto (fun i => Real.log (H.timePath X i ω) * H.timePath X i ω *
      H.latentValue X ω w i / (1 + H.standardized X i ω ^ 2)) atTop
      (𝓝 (-(deriv w 0) / w 0)) :=
  ht.approx.balanced_value hw hw₀ hd hz

theorem balanced_family (m : ℕ) :
    Tendsto (fun i => H.cancelledScale X ω m i *
      H.latentValue X ω (balancedDensity m) i) atTop (𝓝 (-(1 / (m + 3 : ℝ)))) := by
  have hw := balanced_continuous m
  have he := ht.cancelled_payoff hw (by rw [balanced_at_zero]; exact zero_lt_one)
    continuous_id differentiableAt_id ((fiberCoefficient_id hw).trans (balanced_imbalance m))
    (m := m) (v := balancedSlope m) (by rw [centeredSlope_id]; exact balanced_odd m)
  simp only [id_eq, sub_zero, balanced_slope_zero, balanced_at_zero, div_one] at he
  exact he

end Typical

end Rati.SLT.DiscountProbe.ProbePlan
