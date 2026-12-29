/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EvenNormal
import RatiSLT.FiberCancellation

/-! # Observable rates for latent decisions with a general reward prior

The scale of the first global term is 1/log t. After cancellation,
the first surviving odd term contributes a direct Gaussian moment.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open ProductModel Filter Set ScaleIdentity
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ}
  {D : Design} {a : (n : ℕ) → Fin n → Bool} {m : ℕ}
  {g w h v : ℝ → ℝ} {s t u c C q : ℝ}

namespace SublogScore
variable (hs : SublogScore D a)
include hs

theorem fiber (hw : Continuous w) (hw₀ : 0 < w 0) (hg : Continuous g)
    (hd : DifferentiableAt ℝ g 0) :
    Tendsto (fun n => Real.log (time (D n)) *
      (rewardMean w (slice (likelihoods D a n)) g - g 0)) atTop
        (𝓝 (fiberCoefficient w g / w 0)) := by
  have he := hs.latent_limit.mul (hs.concentration.fiber_limit hw hw₀ hg hd)
  rw [one_mul] at he
  refine he.congr fun n => ?_
  have hp := latentCost_pos (continuous_likelihood (D n) (a n)) (likelihood_pos _ _)
  rw [likelihoods, mul_assoc, mul_div_cancel₀ _ hp.ne']

theorem imbalance_value (hw : Continuous w) (hw₀ : 0 < w 0) :
    Tendsto (fun n => Real.log (time (D n)) * rewardMean w (slice (likelihoods D a n)) id)
      atTop (𝓝 (imbalance w / w 0)) := by
  simpa only [id_eq, sub_zero, fiberCoefficient_id hw] using
    hs.fiber hw hw₀ continuous_id differentiableAt_id

theorem fiber_cancelled (hw : Continuous w) (hw₀ : 0 < w 0) (hg : Continuous g)
    (hd : DifferentiableAt ℝ g 0) (hz : fiberCoefficient w g = 0)
    (ho : OddOrder (centeredSlope w g) m v) :
    Tendsto (fun n => Real.log (time (D n)) * time (D n) ^ (m + 1) *
      (rewardMean w (slice (likelihoods D a n)) g - g 0) /
      evenNormal (m + 1) (tilt (D n) (a n))) atTop (𝓝 (-(v 0) / w 0)) := by
  have h₀ := hs.concentration.cancelled hw hw₀ hg hd hz ho (hs.ratios _)
  have he := (hs.latent_limit.mul (hs.even_relative (m + 1))).mul h₀
  rw [one_mul, one_mul] at he
  refine he.congr fun n => ?_
  have hp := latentCost_pos (hs.concentration.cont n) (hs.concentration.pos n)
  have hm := evenMean_pos (hs.concentration.cont n) (hs.concentration.pos n) (m + 1)
  change Real.log (time (D n)) * latentCost (likelihoods D a n) * _ * _ = _
  field_simp

theorem balanced_value (hw : Continuous w) (hw₀ : 0 < w 0) (hd : DifferentiableAt ℝ w 0)
    (hz : imbalance w = 0) :
    Tendsto (fun n => Real.log (time (D n)) * time (D n) *
      rewardMean w (slice (likelihoods D a n)) id / (1 + tilt (D n) (a n) ^ 2))
        atTop (𝓝 (-(deriv w 0) / w 0)) := by
  have ho : OddOrder (centeredSlope w id) 0 (symmetricSlope w) := by
    rw [centeredSlope_id]
    exact oddOrder_zero hw hd
  simpa only [id_eq, sub_zero, symmetricSlope_zero, zero_add, pow_one, evenNormal_one] using
    hs.fiber_cancelled hw hw₀ continuous_id differentiableAt_id
      ((fiberCoefficient_id hw).trans hz) ho

/-- A continuous prior which is positive at zero preserves the leading direct cost. -/
theorem direct_even (hw : Continuous w) (hw₀ : 0 < w 0) (m : ℕ) :
    Tendsto (fun n => time (D n) ^ m * rewardMean w (likelihoods D a n) (evenWeight m) /
      evenNormal m (tilt (D n) (a n))) atTop (𝓝 1) := by
  have hc := hs.concentration
  have he := (hs.even_relative m).mul
    (((hs.ratios m).evaluate hc.cont hc.pos hw).div (hc.direct hw) hw₀.ne')
  rw [one_mul, div_self hw₀.ne'] at he
  refine he.congr fun n => ?_
  rw [rewardMean_direct (hc.cont n) (hc.pos n)]
  have hm := evenMean_pos (hc.cont n) (hc.pos n) m
  change _ * (directMean _ (fun x => evenWeight m x * w x) / evenMean _ m / _) = _
  field_simp

end SublogScore
end Rati.SLT.DiscountProbe.Local
