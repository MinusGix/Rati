/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DirectConcentration

/-! # The leading payoff correction on a product singularity

The first nonlocal term is an integral over the reward axis. The
observable is centered at zero, so the two contributions can cancel.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

variable {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
variable {L : ℕ → ℝ → ℝ}

def fiberCoefficient (w g : ℝ → ℝ) := fiberPrimitive (centeredSlope w g) 1

def imbalance (w : ℝ → ℝ) := ∫ x in (0 : ℝ)..1, w x - w (-x)

theorem fiberCoefficient_eq (hw : Continuous w) (hg : Continuous g)
    (hd : DifferentiableAt ℝ g 0) :
    fiberCoefficient w g =
      ∫ x in (0 : ℝ)..1, ((g x - g 0) * w x + (g (-x) - g 0) * w (-x)) / x := by
  rw [fiberCoefficient, fiberPrimitive_eq (centeredSlope_continuous hw hg hd)]
  congr 1
  ext x
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  rw [eq_div_iff hx, mul_comm, mul_sub, centeredSlope_mul,
    ← neg_neg (x * centeredSlope w g (-x)), ← neg_mul, centeredSlope_mul]
  ring

theorem fiberCoefficient_id (hw : Continuous w) : fiberCoefficient w id = imbalance w := by
  rw [fiberCoefficient, centeredSlope_id, fiberPrimitive_eq hw, imbalance]

theorem scaled_reward (hc : Continuous F) (hp : ∀ x, 0 < F x) (hw : Continuous w)
    (hg : Continuous g) (hd : DifferentiableAt ℝ g 0) (hn : latentMean F w ≠ 0) :
    (rewardMean w (slice F) g - g 0) / latentCost F =
      (fiberCoefficient w g - directMean F (fiberPrimitive (centeredSlope w g))) /
        ((1 - directCost F) * latentMean F w) := by
  have hf := factor_pos hc hp
  rw [latent_centered hc hp hw hg hn, fiberCoefficient,
    ← fiber_posterior hc hp (centeredSlope_continuous hw hg hd), ← factor_identity hc hp]
  rw [mul_assoc (2 * factor F), mul_div_mul_left _ _ (mul_pos zero_lt_two hf).ne',
    div_div, mul_comm]

namespace DirectConcentration
variable (hL : DirectConcentration L)
include hL

theorem fiber_limit (hw : Continuous w) (hw₀ : 0 < w 0) (hg : Continuous g)
    (hd : DifferentiableAt ℝ g 0) :
    Tendsto (fun n => (rewardMean w (slice (L n)) g - g 0) / latentCost (L n))
      atTop (𝓝 (fiberCoefficient w g / w 0)) := by
  have he := hL.direct (fiberPrimitive_continuous (centeredSlope_continuous hw hg hd))
  rw [fiberPrimitive_zero] at he
  have hu := (he.const_sub (fiberCoefficient w g)).div
    ((hL.small.const_sub 1).mul (hL.latent hw)) (by simpa using hw₀.ne')
  rw [sub_zero, sub_zero, one_mul] at hu
  refine hu.congr' ?_
  filter_upwards [(hL.latent hw).eventually (lt_mem_nhds hw₀)] with n hn
  exact (scaled_reward (hL.cont n) (hL.pos n) hw hg hd hn.ne').symm

theorem imbalance_limit (hw : Continuous w) (hw₀ : 0 < w 0) :
    Tendsto (fun n => rewardMean w (slice (L n)) id / latentCost (L n))
      atTop (𝓝 (imbalance w / w 0)) := by
  simpa only [id_eq, sub_zero, fiberCoefficient_id hw] using
    hL.fiber_limit hw hw₀ continuous_id (differentiableAt_id)

theorem preference_positive (hw : Continuous w) (hw₀ : 0 < w 0) (hb : 0 < imbalance w) :
    ∀ᶠ n in atTop, 0 < rewardMean w (slice (L n)) id := by
  filter_upwards [(hL.imbalance_limit hw hw₀).eventually (lt_mem_nhds (div_pos hb hw₀))]
    with n hn
  simpa only [zero_mul] using (lt_div_iff₀ (latentCost_pos (hL.cont n) (hL.pos n))).mp hn

theorem preference_negative (hw : Continuous w) (hw₀ : 0 < w 0) (hb : imbalance w < 0) :
    ∀ᶠ n in atTop, rewardMean w (slice (L n)) id < 0 := by
  filter_upwards [(hL.imbalance_limit hw hw₀).eventually
    (gt_mem_nhds (div_neg_of_neg_of_pos hb hw₀))] with n hn
  simpa only [zero_mul] using (div_lt_iff₀ (latentCost_pos (hL.cont n) (hL.pos n))).mp hn

end DirectConcentration
end Rati.SLT.ProductModel
