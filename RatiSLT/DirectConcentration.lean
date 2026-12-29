/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RewardPrior

/-! # One concentration assumption for both models and all continuous payoffs

The likelihood can be any sequence of positive continuous functions.
Only the direct posterior second moment needs to be controlled.
-/

noncomputable section
namespace Rati.SLT.ProductModel
open MeasureTheory Set Filter ScaleIdentity
open scoped Topology

variable {F g h w : ℝ → ℝ} {x y a b c C : ℝ}
variable {L : ℕ → ℝ → ℝ}

structure DirectConcentration (L : ℕ → ℝ → ℝ) : Prop where
  cont : ∀ n, Continuous (L n)
  pos : ∀ n x, 0 < L n x
  small : Tendsto (fun n => directCost (L n)) atTop (𝓝 0)

namespace DirectConcentration
variable (hL : DirectConcentration L)
include hL

theorem factor_top : Tendsto (fun n => 2 * factor (L n)) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  obtain ⟨B, hb, hh⟩ := ((eventually_ge_atTop (1 : ℝ)).and
    (Real.tendsto_log_atTop.eventually (eventually_gt_atTop (b + 1)))).exists
  have ht := hL.small.const_mul B
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with n hn
  refine le_trans ?_ (factor_lower (hL.cont n) (hL.pos n) hb)
  linarith only [hn, hh]

theorem latent_small : Tendsto (fun n => latentCost (L n)) atTop (𝓝 0) := by
  refine ((hL.small.const_sub 1).div_atTop hL.factor_top).congr fun n => ?_
  rw [← factor_identity (hL.cont n) (hL.pos n),
    mul_div_cancel_left₀ _ (mul_pos zero_lt_two (factor_pos (hL.cont n) (hL.pos n))).ne']

theorem direct (hg : Continuous g) :
    Tendsto (fun n => directMean (L n) g) atTop (𝓝 (g 0)) :=
  directMean_limit hL.cont hL.pos hL.small hg

theorem latent (hg : Continuous g) :
    Tendsto (fun n => latentMean (L n) g) atTop (𝓝 (g 0)) :=
  latentMean_limit hL.cont hL.pos hL.latent_small hg

theorem direct_reward (hw : Continuous w) (hw₀ : 0 < w 0) (hg : Continuous g) :
    Tendsto (fun n => rewardMean w (L n) g) atTop (𝓝 (g 0)) := by
  have he := (hL.direct (hg.mul hw)).div (hL.direct hw) hw₀.ne'
  simp only [Pi.mul_apply, mul_div_cancel_right₀ _ hw₀.ne'] at he
  exact he.congr fun n => (rewardMean_direct (hL.cont n) (hL.pos n) w g).symm

theorem latent_reward (hw : Continuous w) (hw₀ : 0 < w 0) (hg : Continuous g) :
    Tendsto (fun n => rewardMean w (slice (L n)) g) atTop (𝓝 (g 0)) := by
  have he := (hL.latent (hg.mul hw)).div (hL.latent hw) hw₀.ne'
  simp only [Pi.mul_apply, mul_div_cancel_right₀ _ hw₀.ne'] at he
  exact he.congr fun n => (rewardMean_latent (hL.cont n) (hL.pos n) w g).symm

end DirectConcentration
end Rati.SLT.ProductModel
