/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FiberAsymmetry
import RatiSLT.PowerConcentration

/-! # Decision scale when the leading fiber integral cancels

After cancellation, divide by the latent second moment times a
direct even moment. The first nonzero odd term of the centered
slope gives a local coefficient with a minus sign.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

variable {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
variable {L : ℕ → ℝ → ℝ}
variable {m : ℕ} {v : ℝ → ℝ}

theorem MomentRatio.primitive_limit (hr : MomentRatio L (m + 1))
    (hL : DirectConcentration L) (hh : Continuous h) (ho : OddOrder h m v) :
    Tendsto (fun n => directMean (L n) (fiberPrimitive h) / evenMean (L n) (m + 1))
      atTop (𝓝 (v 0)) := by
  have ht := hr.evaluate hL.cont hL.pos (fiberAverage_continuous ho.continuous m)
  rw [fiberAverage_zero] at ht
  rw [show fiberPrimitive h = _ from funext (ho.primitive hh)]
  exact ht

theorem DirectConcentration.cancelled (hL : DirectConcentration L)
    (hw : Continuous w) (hw₀ : 0 < w 0) (hg : Continuous g) (hd : DifferentiableAt ℝ g 0)
    (hz : fiberCoefficient w g = 0) (ho : OddOrder (centeredSlope w g) m v)
    (hr : MomentRatio L (m + 1)) :
    Tendsto (fun n => (rewardMean w (slice (L n)) g - g 0) /
      (latentCost (L n) * evenMean (L n) (m + 1))) atTop (𝓝 (-(v 0) / w 0)) := by
  have hh := hr.primitive_limit hL (centeredSlope_continuous hw hg hd) ho
  have he := hh.neg.div ((hL.small.const_sub 1).mul (hL.latent hw)) (by simpa using hw₀.ne')
  rw [sub_zero, one_mul] at he
  refine he.congr' ?_
  filter_upwards [(hL.latent hw).eventually (lt_mem_nhds hw₀)] with n hn
  rw [← div_div, scaled_reward (hL.cont n) (hL.pos n) hw hg hd hn.ne', hz, zero_sub]
  simp only [Pi.div_apply, neg_div, div_div, mul_comm
    (evenMean (L n) (m + 1))]

theorem DirectConcentration.balanced (hL : DirectConcentration L)
    (hw : Continuous w) (hw₀ : 0 < w 0) (hd : DifferentiableAt ℝ w 0)
    (hz : imbalance w = 0) (hr : MomentRatio L 1) :
    Tendsto (fun n => rewardMean w (slice (L n)) id /
      (latentCost (L n) * directCost (L n))) atTop (𝓝 (-(deriv w 0) / w 0)) := by
  have ho : OddOrder (centeredSlope w id) 0 (symmetricSlope w) := by
    rw [centeredSlope_id]
    exact oddOrder_zero hw hd
  have he := hL.cancelled hw hw₀ continuous_id differentiableAt_id
    ((fiberCoefficient_id hw).trans hz) ho hr
  simp only [id_eq, sub_zero, symmetricSlope_zero] at he
  exact he

theorem DirectConcentration.centered_derivative (hL : DirectConcentration L)
    (hw : Continuous w) (hw₀ : 0 < w 0) (hg : Continuous g) (hd : DifferentiableAt ℝ g 0)
    (hz : fiberCoefficient w g = 0) (hs : DifferentiableAt ℝ (centeredSlope w g) 0)
    (hr : MomentRatio L 1) :
    Tendsto (fun n => (rewardMean w (slice (L n)) g - g 0) /
      (latentCost (L n) * directCost (L n))) atTop
      (𝓝 (-(deriv (centeredSlope w g) 0) / w 0)) := by
  have he := hL.cancelled hw hw₀ hg hd hz
    (oddOrder_zero (centeredSlope_continuous hw hg hd) hs) hr
  rw [symmetricSlope_zero] at he
  exact he

end Rati.SLT.ProductModel
