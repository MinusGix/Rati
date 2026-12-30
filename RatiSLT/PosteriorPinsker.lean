/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorEntropy

/-! # Joint control of predictive and posterior total variation

A measurable report in the unit interval can be implemented
as the success probability of a binary observation. This
transfers the finite Pinsker inequality to all reports and,
in particular, to the supremum over posterior events.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning MeasureTheory Real Set Filter
open scoped ENNReal Topology
variable {W Y : Type*} [MeasurableSpace W] [Fintype Y] (P : LawFamily W Y)
    {μ ν : Measure W} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    {g : W → ℝ} {y : Y} {p q : unitInterval}

def reportLaw (hg : Measurable g) (hr : ∀ w, g w ∈ Icc (0 : ℝ) 1) : LawFamily W Bool where
  law w := ProbDist.mix (g w) (hr w).1 (hr w).2 (ProbDist.dirac false) (ProbDist.dirac true)
  measurable y := by
    simp only [ProbDist.mix_apply]
    exact ((measurable_const.sub hg).mul_const _).add (hg.mul_const _)

theorem reportLaw_mean (hg : Measurable g) (hr : ∀ w, g w ∈ Icc (0 : ℝ) 1)
    (μ : Measure W) [IsProbabilityMeasure μ] :
    (reportLaw hg hr).average μ true = ∫ w, g w ∂μ := by
  simp [average_apply, reportLaw]

theorem report_pinsker (h : InformationTheory.klDiv μ ν ≠ ∞)
    (hg : Measurable g) (hr : ∀ w, g w ∈ Icc (0 : ℝ) 1) :
    |(∫ w, g w ∂μ) - ∫ w, g w ∂ν| ≤ √((InformationTheory.klDiv μ ν).toReal / 2) := by
  let F := reportLaw hg hr
  have he := abs_event_sub_le_tvDist (F.average μ) (F.average ν) {true}
  simp only [Finset.sum_singleton, F, reportLaw_mean] at he
  have ha := F.average_ac (InformationTheory.klDiv_ne_top_iff.mp h).1
  exact he.trans ((tvDist_le_sqrt_klDiv _ _ ha).trans
    (sqrt_le_sqrt (div_le_div_of_nonneg_right (F.kl_chain_bounds h).1.2 zero_le_two)))

theorem posterior_pinsker (h : InformationTheory.klDiv μ ν ≠ ∞) (hy : 0 < P.average μ y) :
    P.posteriorTV μ ν y ≤ √(P.posteriorKL μ ν y / 2) := by
  have := P.posteriorMeasure_probability hy
  have := P.posteriorMeasure_probability
    (P.average_positive (InformationTheory.klDiv_ne_top_iff.mp h).1 hy)
  refine P.posteriorTV_le μ ν y fun s hs => ?_
  have he := report_pinsker (P.posteriorKL_finite h y) (bounded_event hs).measurable
    (eventValue_mem s)
  rwa [P.posteriorMeasure_integral, P.posteriorMeasure_integral] at he

def meanSquareTV (μ ν : Measure W) [IsProbabilityMeasure μ] :=
  (P.average μ).expect (fun y => P.posteriorTV μ ν y ^ 2)

theorem posterior_tv_budget (h : InformationTheory.klDiv μ ν ≠ ∞) :
    2 * P.meanSquareTV μ ν ≤ P.meanPosteriorKL μ ν := by
  unfold meanSquareTV meanPosteriorKL ProbDist.expect
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun y _ => ?_
  rcases ((P.average μ).nonneg y).eq_or_lt with hy|hy
  · simp [← hy]
  have hn := (abs_nonneg _).trans (P.le_posteriorTV μ ν MeasurableSet.empty y)
  have he := pow_le_pow_left₀ hn (P.posterior_pinsker h hy) 2
  have ht : 0 ≤ P.posteriorKL μ ν y := ENNReal.toReal_nonneg
  rw [sq_sqrt (div_nonneg ht zero_le_two)] at he
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (by linarith only [he]) hy.le

theorem variation_budget (h : InformationTheory.klDiv μ ν ≠ ∞) :
    2 * (tvDist (P.average μ) (P.average ν) ^ 2 + P.meanSquareTV μ ν) ≤
      (InformationTheory.klDiv μ ν).toReal := by
  rw [P.kl_chain h, mul_add]
  exact add_le_add (pinsker_ineq _ _ (P.average_ac (InformationTheory.klDiv_ne_top_iff.mp h).1))
    (P.posterior_tv_budget h)

end Rati.SLT.LawFamily
