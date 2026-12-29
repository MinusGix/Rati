/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AffinityBound
import RatiSLT.BatchEstimation

/-! # An exact comparison of population record distributions

Relative to the fair record law, the inner product of two
conditional densities is a binomial kernel. Averaging over the
two populations gives a finite weighted sum of moment products.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

def fair (m : ℕ) := (choice 0).iid m

theorem fair_pos (m : ℕ) (a : Row m) : 0 < fair m a := by
  rw [fair, ProbDist.iid_apply]
  exact Finset.prod_pos fun _ _ => choice_pos _ _

def cross (p q : ProbDist (Row m) ℝ) := ∑ a, p a * q a / fair m a

theorem cross_symm (p q : ProbDist (Row m) ℝ) : cross p q = cross q p :=
  Finset.sum_congr rfl fun a _ => by rw [mul_comm]

theorem cross_population (m : ℕ) (d : ℝ) (μ : Population) (q : ProbDist (Row m) ℝ) :
    cross ((records m d).population μ) q =
      ∫ x, cross ((records m d).law x) q ∂(μ : Measure Signal) := by
  simpa only [cross, population, ProbDist.expect, ← mul_div_assoc] using
    (records m d).average_expect (μ : Measure Signal) (fun a => q a / fair m a)

private theorem one_action (u v : ℝ) :
    ∑ a, choice u a * choice v a / choice 0 a = tanh u * tanh v + 1 := by
  have hs (z : ℝ) : choice z true + choice z false = 1 := by
    simpa only [Fintype.sum_bool] using (choice z).sum_eq_one
  have hh := congrArg₂ (· * ·) (hs u) (hs v)
  rw [Fintype.sum_bool, ← ProbePlan.sign_mean u, ← ProbePlan.sign_mean v]
  simp only [choice_zero, ProbDist.uniform_apply, Fintype.card_bool, Nat.cast_ofNat,
    div_inv_eq_mul]
  linarith

theorem conditional_cross (m : ℕ) (d : ℝ) (x y : Signal) :
    cross ((records m d).law x) ((records m d).law y) =
      (tanh (d * x.val) * tanh (d * y.val) + 1) ^ m := by
  have h := Fintype.prod_sum (fun _ : Fin m =>
    fun a => choice (d * x.val) a * choice (d * y.val) a / choice 0 a)
  simp only [one_action, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_div_distrib, Finset.prod_mul_distrib] at h
  exact h.symm

/-- Moment of the conditional mean of a sign. -/
def linkedMoment (d : ℝ) (j : ℕ) (μ : Population) :=
  ∫ x, tanh (d * x.val) ^ j ∂(μ : Measure Signal)

theorem link_analytic (x : ℝ) : AnalyticAt ℝ tanh x := by
  simp only [show tanh = fun z => (exp z - exp (-z)) / (exp z + exp (-z)) by
    ext z; rw [tanh_eq]]
  have h : AnalyticAt ℝ (fun z : ℝ => exp (-z)) x :=
    AnalyticAt.rexp' (by fun_prop)
  exact (analyticAt_rexp.sub h).div (analyticAt_rexp.add h)
    (add_pos (exp_pos _) (exp_pos _)).ne'

theorem linked_integrable (d : ℝ) (j : ℕ) (μ : Population) :
    Integrable (fun x : Signal => tanh (d * x.val) ^ j) (μ : Measure Signal) := by
  have hc : Continuous tanh :=
    continuous_iff_continuousAt.mpr fun x => (link_analytic x).continuousAt
  have hf : Continuous fun x : Signal => tanh (d * x.val) ^ j :=
    (hc.comp (continuous_const.mul continuous_subtype_val)).pow j
  exact hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem one_sided_cross (m : ℕ) (d : ℝ) (x : Signal) (ν : Population) :
    cross ((records m d).law x) ((records m d).population ν) =
      ∑ j ∈ Finset.range (m + 1), tanh (d * x.val) ^ j * linkedMoment d j ν * m.choose j := by
  rw [cross_symm, cross_population]
  simp_rw [conditional_cross, add_pow, one_pow, mul_one, mul_pow]
  rw [integral_finsetSum _ (fun j _ => ((linked_integrable d j ν).mul_const _).mul_const _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_mul_const, mul_comm _ (linkedMoment _ _ ν)]
  rfl

theorem population_cross (m : ℕ) (d : ℝ) (μ ν : Population) :
    cross ((records m d).population μ) ((records m d).population ν) =
      ∑ j ∈ Finset.range (m + 1), linkedMoment d j μ * linkedMoment d j ν * m.choose j := by
  rw [cross_population]
  simp_rw [one_sided_cross]
  rw [integral_finsetSum _ (fun j _ => ((linked_integrable d j μ).mul_const _).mul_const _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_mul_const]
  rfl

/-- A finite exact identity, with no local or large-sample
approximation. In particular the order j contribution is weighted by
the number of ways to choose j actions from one record. -/
theorem reference_expansion (m : ℕ) (d : ℝ) (μ ν : Population) :
    (fair m).referenceDistance ((records m d).population μ) ((records m d).population ν) =
      ∑ j ∈ Finset.range (m + 1), m.choose j * (linkedMoment d j μ - linkedMoment d j ν) ^ 2 := by
  have hh (p q : ProbDist (Row m) ℝ) :
      (fair m).referenceDistance p q = cross p p - 2 * cross p q + cross q q := by
    rw [ProbDist.referenceDistance, cross, cross, cross, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hh, population_cross, population_cross, population_cross, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Rati.SLT.DiscountProbe.FreshPanel
