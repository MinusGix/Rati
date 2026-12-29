/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CountableMixture
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Analysis.Normed.Group.Tannery

/-! # Convergence of integrals under a geometric mixture

A common bound on component integrals suffices for passing
their limits through the mixture. The integrands themselves
may become unbounded as the sample size changes.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory ProbabilityTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [MeasurableSpace W] {x : W}
    (ρ : ℕ → ProbabilityMeasure W)
variable {f : W → ℝ} {F : ℕ → W → ℝ} {μ : Measure W}

theorem component_ac (j : ℕ) :
    (ρ j : Measure W) ≪ (geometricMixture ρ : Measure W) := by
  refine Measure.absolutelyContinuous_sum_right (μs := fun i =>
    ENNReal.ofReal (challengeWeight 0 i) • (ρ i : Measure W)) j ?_
  exact Measure.absolutelyContinuous_smul (ENNReal.ofReal_pos.mpr
    (challengeWeight_pos zero_lt_one _)).ne'

theorem geometric_ac (h : ∀ j, (ρ j : Measure W) ≪ μ) :
    (geometricMixture ρ : Measure W) ≪ μ :=
  Measure.absolutelyContinuous_sum_left (μs := fun j =>
    ENNReal.ofReal (challengeWeight 0 j) • (ρ j : Measure W)) (fun j => (h j).smul_left _)

theorem geometric_integral (hi : Integrable f (geometricMixture ρ : Measure W)) :
    (∫ w, f w ∂(geometricMixture ρ : Measure W)) =
      ∑' j, challengeWeight 0 j * ∫ w, f w ∂(ρ j : Measure W) := by
  let m := fun i => ENNReal.ofReal (challengeWeight 0 i) • (ρ i : Measure W)
  refine (integral_sum_measure (μ := m) hi).trans (tsum_congr fun j => ?_)
  unfold m
  rw [integral_smul_measure, smul_eq_mul, ENNReal.toReal_ofReal
    (challengeWeight_pos zero_lt_one j).le]

theorem geometric_limit (hi : ∀ᶠ n in atTop, Integrable (F n) (geometricMixture ρ : Measure W))
    (ht : ∀ j, Tendsto (fun n => ∫ w, F n w ∂(ρ j : Measure W)) atTop (𝓝 0))
    (hb : ∃ b : ℝ, ∀ᶠ n in atTop, ∀ j, |∫ w, F n w ∂(ρ j : Measure W)| ≤ b) :
    Tendsto (fun n => ∫ w, F n w ∂(geometricMixture ρ : Measure W)) atTop (𝓝 0) := by
  obtain ⟨b, hu⟩ := hb
  have h := tendsto_tsum_of_dominated_convergence (𝓕 := atTop)
    (f := fun n j => challengeWeight 0 j * ∫ w, F n w ∂(ρ j : Measure W))
    (g := fun _ => 0) ((summable_geometric_two' (1 - 0)).mul_right b)
    (fun j => by simpa only [mul_zero] using (ht j).const_mul (challengeWeight 0 j))
    (by
      filter_upwards [hu] with n hn j
      have hp := challengeWeight_pos zero_lt_one j
      rw [Real.norm_eq_abs, abs_mul, abs_of_pos hp]
      exact mul_le_mul_of_nonneg_left (hn j) hp.le)
  rw [tsum_zero] at h
  exact h.congr' (hi.mono fun n hn => (geometric_integral ρ hn).symm)

end Rati.SLT.LawFamily
