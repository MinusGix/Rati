/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.CostBands

/-! # Large reversals from an arbitrarily small prior change

An extra atom with probability t has negligible effect at every
fixed sample size as t tends to zero. Yet the upper limit in
sample size is the larger square for every positive t.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {r s u p q c a b ε : ℝ}
variable {t : ℝ}
open Rati.Learning Rati.Learning.Occupation
open ScaleIdentity

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}

theorem eventually_fraction : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Ioo (0 : ℝ) 1 :=
  Ioo_mem_nhdsGT zero_lt_one

variable (hr : 0 < r) (hb : b ∈ Ioc r 1)
include hr hb

theorem twoRadii_fixed (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    Tendsto (fun t => H.latentLoss X ω (twoRadii r b t) n) (𝓝[>] 0) (𝓝 (r ^ 2)) := by
  let F := slice (H.signalLikelihood X n ω)
  have hf : 0 < F r := slice_positive (continuous_likelihood _ _) (likelihood_pos _ _) r
  let A (t : ℝ) := (1 - t) * (r ^ 2 * F r) + t * (b ^ 2 * F b)
  let B (t : ℝ) := (1 - t) * F r + t * F b
  have hi : Continuous A := by unfold A; fun_prop
  have hj : Continuous B := by unfold B; fun_prop
  have hz : B 0 ≠ 0 := by simpa [B] using hf.ne'
  have hl := (hi.tendsto 0).div (hj.tendsto 0) hz
  rw [show A 0 / B 0 = r ^ 2 by simp [A, B, hf.ne']] at hl
  refine (tendsto_nhdsWithin_of_tendsto_nhds hl).congr' ?_
  filter_upwards [eventually_fraction] with t ht
  rw [latentLoss, priorCost, posteriorMean, twoRadii_integral hr hb ht,
    twoRadii_integral hr hb ht]
  rfl

theorem twoRadii_lower_limit :
    Tendsto (fun t => costProfile (twoRadii r b t) r 1) (𝓝[>] 0) (𝓝 (r ^ 2)) := by
  let A (t : ℝ) := (1 - t) * r + t * b
  let B (t : ℝ) := (1 - t) / r + t / b
  have hi : Continuous A := by unfold A; fun_prop
  have hj : Continuous B := by unfold B; fun_prop
  have hz : B 0 ≠ 0 := by simp [B, hr.ne']
  have hl := (hi.tendsto 0).div (hj.tendsto 0) hz
  rw [show A 0 / B 0 = r ^ 2 by simp [A, B, sq]] at hl
  refine (tendsto_nhdsWithin_of_tendsto_nhds hl).congr' ?_
  filter_upwards [eventually_fraction] with t ht
  rw [twoRadii_lower hr hb ht, twoRadii_zero hr hb ht]
  rfl

theorem twoRadii_width_limit :
    Tendsto (fun t => costWidth (twoRadii r b t) r) (𝓝[>] 0) (𝓝 (b ^ 2 - r ^ 2)) := by
  refine ((twoRadii_lower_limit hr hb).const_sub (b ^ 2)).congr' ?_
  filter_upwards [eventually_fraction] with t ht
  rw [costWidth, twoRadii_upper hr hb ht]

theorem twoRadii_share_limit (c : ℝ) :
    Tendsto (fun t => 1 - crossingRank (twoRadii r b t) r c) (𝓝[>] 0) (𝓝 1) := by
  have hh : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have he := ((hh.div (hh.const_sub 1) (by norm_num)).const_mul
    ((r * (b ^ 2 - c)) / (b * (c - r ^ 2)))).const_sub 1
  simp only [zero_div, mul_zero, sub_zero] at he
  refine he.congr' ?_
  filter_upwards [eventually_fraction] with t ht
  rw [twoRadii_rank hr hb ht]
  rfl

namespace NormalSignal
variable (h : H.NormalSignal r X ω)
include h

theorem twoRadii_limits (ht : t ∈ Ioo (0 : ℝ) 1) :
    liminf (H.latentLoss X ω (twoRadii r b t)) atTop = zeroCost (twoRadii r b t) ∧
      limsup (H.latentLoss X ω (twoRadii r b t)) atTop = b ^ 2 := by
  have hm := twoRadii_mass hr hb ht
  have hh := cost_extrema hm (h.profile_cluster hm hr.ne')
  rwa [abs_of_pos hr, twoRadii_lower hr hb ht, twoRadii_upper hr hb ht] at hh

/-- The orders of the sample-size and small-contamination limits disagree. -/
theorem different_limits :
    Tendsto (fun t => limsup (H.latentLoss X ω (twoRadii r b t)) atTop)
      (𝓝[>] 0) (𝓝 (b ^ 2)) ∧
      limsup (fun n => limsup (fun t => H.latentLoss X ω (twoRadii r b t) n) (𝓝[>] 0))
        atTop = r ^ 2 ∧ r ^ 2 < b ^ 2 := by
  refine ⟨tendsto_const_nhds.congr' ?_, ?_, pow_lt_pow_left₀ hb.1 hr.le (by decide)⟩
  · filter_upwards [eventually_fraction] with t ht
    exact (h.twoRadii_limits hr hb ht).2.symm
  simp only [(twoRadii_fixed hr hb H X ω _).limsup_eq]
  exact tendsto_const_nhds.limsup_eq

theorem rare_reversals (hc : c ∈ Ioo (r ^ 2) (b ^ 2)) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ),
      CrossesWithMargin (H.latentLoss X ω (twoRadii r b t)) c ∧
      Tendsto (fraction (H.fisherStep r X ω) (fun i => H.latentLoss X ω (twoRadii r b t) i < c))
        atTop (𝓝 (1 - crossingRank (twoRadii r b t) r c)) := by
  filter_upwards [eventually_fraction, (twoRadii_lower_limit hr hb).eventually
    (gt_mem_nhds hc.1)] with t ht hl
  have hm := twoRadii_mass hr hb ht
  have hp : c ∈ crossingPrices (twoRadii r b t) |r| := by
    rw [abs_of_pos hr, crossingPrices, twoRadii_upper hr hb ht]
    exact ⟨hl, hc.2⟩
  refine ⟨?_, ?_⟩
  · refine (crosses_iff_between (latentLoss_range hm _ _ _) ?_).mpr hp
    intro x
    rw [h.profile_cluster hm hr.ne', limitingCosts_eq]
  simpa only [abs_of_pos hr] using h.crossing_frequency hm hp

end NormalSignal
end Rati.SLT.DiscountProbe.ProbePlan
