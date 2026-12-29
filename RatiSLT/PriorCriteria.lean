/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbeSlice
import RatiSLT.RewardSupport

/-! # Two criteria on the same sequence of empirical records

Support at zero suffices for the direct signal. With an independent
uniform amplitude the stronger inverse-mass condition is exact.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory ProductModel Filter Set ScaleIdentity
open scoped ENNReal Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ}
  {D : Design} {a : (n : ℕ) → Fin n → Bool} {m : ℕ}
  {g w h v : ℝ → ℝ} {s t u c C q : ℝ}
variable {μ : Measure ℝ} [IsFiniteMeasure μ]

namespace SublogScore
variable (hs : SublogScore D a)
include hs

theorem score_strength :
    Tendsto (fun n => score (D n) 0 (a n) / strength (D n)) atTop (𝓝 0) := by
  have ht := hs.small_score.mul ((hs.strength_top.const_div_atTop 2).add_const 1)
  rw [zero_mul] at ht
  refine ht.congr' ?_
  filter_upwards [hs.strength_top.eventually (eventually_gt_atTop 0)] with n hn
  have hh := time_pos (D n)
  unfold time at *
  field_simp

theorem direct_supported (h : 0 ∈ μ.support) :
    Tendsto (fun n => priorCost μ (likelihoods D a n)) atTop (𝓝 0) := by
  refine designCost_recovers_signal (g := fun x => x ^ 2) measurableSet_Icc (measure_ne_top _ _)
    (by fun_prop) (fun _ hx => sq_mem hx) measurable_id (fun _ hx => abs_le.mpr hx)
    (by norm_num) (local_mass h) ?_ hs.bounded hs.strength_top hs.score_strength
  intro c hc
  refine ⟨Real.sqrt c, by positivity, ?_⟩
  intro x _ hx
  simp only [id_eq, sub_zero] at hx
  simpa only [sq_abs, Real.sq_sqrt hc.le] using pow_le_pow_left₀ (abs_nonneg _) hx 2

theorem direct_iff (hμ : μ ProductModel.unitInterval ≠ 0) :
    Tendsto (fun n => priorCost μ (likelihoods D a n)) atTop (𝓝 0) ↔ 0 ∈ μ.support :=
  ⟨support_of_cost hμ hs.concentration.cont hs.concentration.pos, hs.direct_supported⟩

theorem direct_continuous (h : 0 ∈ μ.support) (hg : Continuous g) :
    Tendsto (fun n => posteriorMean μ ProductModel.unitInterval g (likelihoods D a n)) atTop
      (𝓝 (g 0)) := by
  have hm := (Measure.mem_support_iff_forall 0).mp h ProductModel.unitInterval
    (Icc_mem_nhds (by norm_num) zero_lt_one)
  exact prior_payoff_limit hm.ne' hs.concentration.cont hs.concentration.pos
    (hs.direct_supported h) hg

theorem latent_iff (hμ : μ ProductModel.unitInterval ≠ 0) :
    Tendsto (fun n => priorCost μ (slice (likelihoods D a n))) atTop (𝓝 0) ↔
      inverseMass μ = ∞ := by
  simpa only [priorCost, sliceWeight_posterior (hs.concentration.cont _) (hs.concentration.pos _)]
    using hs.slice_limit.cost_iff hμ

theorem latent_continuous (hμ : μ ProductModel.unitInterval ≠ 0) (hi : inverseMass μ = ∞)
    (hg : Continuous g) :
    Tendsto (fun n => posteriorMean μ ProductModel.unitInterval g (slice (likelihoods D a n))) atTop
      (𝓝 (g 0)) :=
  (hs.slice_limit.infinite_payoff hμ hi hg).congr fun n =>
    sliceWeight_posterior (hs.concentration.cont n) (hs.concentration.pos n) _ _

theorem latent_limit_cost (hμ : μ ProductModel.unitInterval ≠ 0) (hf : inverseMass μ ≠ ∞) :
    Tendsto (fun n => priorCost μ (slice (likelihoods D a n))) atTop
      (𝓝 ((∫ x in ProductModel.unitInterval, |x| ∂μ) / (inverseMass μ).toReal)) :=
  (hs.slice_limit.finite_cost hμ hf).congr fun n =>
    sliceWeight_posterior (hs.concentration.cont n) (hs.concentration.pos n) _ _

theorem latent_uniform (hμ : μ ProductModel.unitInterval ≠ 0) (hf : inverseMass μ ≠ ∞)
    (s t : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ g : ℝ → ℝ, AEStronglyMeasurable g (μ.restrict ProductModel.unitInterval) →
      (∀ᵐ x ∂μ.restrict ProductModel.unitInterval, g x ∈ Icc s t) →
      |posteriorMean μ ProductModel.unitInterval g (slice (likelihoods D a n)) -
        posteriorMean μ ProductModel.unitInterval g reciprocalWeight| < ε := by
  filter_upwards [hs.slice_limit.uniform hμ hf s t hε] with n hn g hg hb
  rw [← sliceWeight_posterior (hs.concentration.cont n) (hs.concentration.pos n)]
  exact hn g hg hb

end SublogScore
end Rati.SLT.DiscountProbe.Local
