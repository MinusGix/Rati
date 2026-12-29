/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorPinsker

/-! # Merging in relative entropy under arbitrary finite experiments

The observations can vary with sample size. No nesting,
sample growth or consistency assumptions are required.
Every expectation uses the first learner's predictive law.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {W : Type*} [MeasurableSpace W] {Y : ℕ → Type*} [∀ n, Fintype (Y n)]
    {μ ν : ℕ → ProbabilityMeasure W} (P : ∀ n, LawFamily W (Y n))

def MergesInKL (μ ν : ℕ → ProbabilityMeasure W) :=
  Tendsto (fun n => InformationTheory.klDiv (μ n : Measure W) (ν n : Measure W)) atTop (𝓝 0)

theorem MergesInKL.finite (h : MergesInKL μ ν) :
    ∀ᶠ n in atTop, InformationTheory.klDiv (μ n : Measure W) (ν n : Measure W) ≠ ∞ :=
  (h.eventually (gt_mem_nhds ENNReal.zero_lt_top)).mono fun _ hn => ne_of_lt hn

theorem MergesInKL.real (h : MergesInKL μ ν) :
    Tendsto (fun n => (InformationTheory.klDiv (μ n : Measure W) (ν n : Measure W)).toReal)
      atTop (𝓝 0) := by
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h
  rw [ENNReal.toReal_zero] at ht
  exact ht

theorem MergesInKL.of_real
    (hf : ∀ᶠ n in atTop, InformationTheory.klDiv (μ n : Measure W) (ν n : Measure W) ≠ ∞)
    (ht : Tendsto (fun n => (InformationTheory.klDiv (μ n : Measure W)
      (ν n : Measure W)).toReal) atTop (𝓝 0)) :
    MergesInKL μ ν := by
  have hh := ENNReal.tendsto_ofReal ht
  rw [ENNReal.ofReal_zero] at hh
  exact hh.congr' (hf.mono fun _ hn => ENNReal.ofReal_toReal hn)

theorem MergesInKL.predictive (h : MergesInKL μ ν) :
    Tendsto (fun n => klDiv ((P n).average (μ n : Measure W)) ((P n).average (ν n : Measure W)))
      atTop (𝓝 0) := by
  have h₁ := h.finite.mono fun n hn => ((P n).kl_chain_bounds hn).1
  exact tendsto_const_nhds.squeeze' h.real (h₁.mono fun _ hn => hn.1) (h₁.mono fun _ hn => hn.2)

theorem MergesInKL.posterior (h : MergesInKL μ ν) :
    Tendsto (fun n => (P n).meanPosteriorKL (μ n : Measure W) (ν n : Measure W))
      atTop (𝓝 0) := by
  have h₁ := h.finite.mono fun n hn => ((P n).kl_chain_bounds hn).2
  exact tendsto_const_nhds.squeeze' h.real (h₁.mono fun _ hn => hn.1) (h₁.mono fun _ hn => hn.2)

theorem MergesInKL.variation (h : MergesInKL μ ν) :
    Tendsto (fun n => tvDist ((P n).average (μ n : Measure W)) ((P n).average (ν n : Measure W)) ^ 2
      + (P n).meanSquareTV (μ n : Measure W) (ν n : Measure W)) atTop (𝓝 0) := by
  have ht := h.real.div_const 2
  rw [zero_div] at ht
  refine tendsto_const_nhds.squeeze' ht (.of_forall fun n => add_nonneg (sq_nonneg _)
    (Finset.sum_nonneg fun _ _ => mul_nonneg (((P n).average _).nonneg _) (sq_nonneg _))) ?_
  filter_upwards [h.finite] with n hn
  exact (le_div_iff₀' zero_lt_two).mpr ((P n).variation_budget hn)

end Rati.SLT.LawFamily
