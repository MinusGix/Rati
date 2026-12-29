/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.AffinityBound
import RatiSLT.BatchEstimation

/-! # Comparing record distributions around any reference signal

The orthogonal expansion still has binomial weights when the
reference action law is biased. Each conditional mean is centered
at the reference mean and scaled by the reference standard deviation.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}

theorem link_analytic (x : ℝ) : AnalyticAt ℝ tanh x := by
  simp only [show tanh = fun z => (exp z - exp (-z)) / (exp z + exp (-z)) by
    ext z; rw [tanh_eq]]
  have h : AnalyticAt ℝ (fun z : ℝ => exp (-z)) x :=
    AnalyticAt.rexp' (by fun_prop)
  exact (analyticAt_rexp.sub h).div (analyticAt_rexp.add h)
    (add_pos (exp_pos _) (exp_pos _)).ne'

def centerLink (t z : ℝ) := (tanh z - tanh t) * cosh t

theorem centerLink_zero (z : ℝ) : centerLink 0 z = tanh z := by simp [centerLink]

theorem choice_split (z : ℝ) : choice z true = (1 + tanh z)/2 ∧
    choice z false = (1 - tanh z)/2 := by
  have hs : choice z true + choice z false = 1 := by
    simpa only [Fintype.sum_bool] using (choice z).sum_eq_one
  rw [← ProbePlan.sign_mean z]
  constructor <;> linarith

theorem centered_one (t u v : ℝ) :
    ∑ a, choice u a * choice v a / choice t a = centerLink t u * centerLink t v + 1 := by
  have hp : 0 < 1 + tanh t := by linarith [(choice_split t).1, choice_pos t true]
  have hn : 0 < 1 - tanh t := by linarith [(choice_split t).2, choice_pos t false]
  have he : cosh t ^ 2 = ((1 + tanh t) * (1 - tanh t))⁻¹ := by
    rw [← sq_sub_sq, one_pow, tanh_sech, inv_inv]
  rw [Fintype.sum_bool, (choice_split t).1, (choice_split t).2, (choice_split u).1,
    (choice_split u).2, (choice_split v).1, (choice_split v).2, centerLink, centerLink,
    mul_mul_mul_comm _ (cosh t) _ (cosh t), ← sq, he]
  field_simp
  ring

def refCross (t : ℝ) (p q : ProbDist (Row m) ℝ) :=
  ∑ a, p a * q a / (choice t).iid m a

theorem refCross_symm (t : ℝ) (p q : ProbDist (Row m) ℝ) : refCross t p q = refCross t q p :=
  Finset.sum_congr rfl fun a _ => by rw [mul_comm]

theorem refCross_population (t : ℝ) (m : ℕ) (d : ℝ) (μ : Population)
    (q : ProbDist (Row m) ℝ) :
    refCross t ((records m d).population μ) q =
      ∫ x, refCross t ((records m d).law x) q ∂(μ : Measure Signal) := by
  simpa only [refCross, population, ProbDist.expect, ← mul_div_assoc] using
    (records m d).average_expect (μ : Measure Signal) (fun a => q a / (choice t).iid m a)

theorem conditional_refCross (t : ℝ) (m : ℕ) (d : ℝ) (x y : Signal) :
    refCross t ((records m d).law x) ((records m d).law y) =
      (centerLink t (d * x.val) * centerLink t (d * y.val) + 1) ^ m := by
  have h := Fintype.prod_sum (fun _ : Fin m =>
    fun a => choice (d * x.val) a * choice (d * y.val) a / choice t a)
  simp only [centered_one, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    Finset.prod_div_distrib, Finset.prod_mul_distrib] at h
  exact h.symm

def centeredMoment (t d : ℝ) (j : ℕ) (μ : Population) :=
  ∫ x, centerLink t (d * x.val) ^ j ∂(μ : Measure Signal)

theorem centered_integrable (t d : ℝ) (j : ℕ) (μ : Population) :
    Integrable (fun x : Signal => centerLink t (d * x.val) ^ j) (μ : Measure Signal) := by
  have hc : Continuous tanh :=
    continuous_iff_continuousAt.mpr fun x => (link_analytic x).continuousAt
  have hf : Continuous fun x : Signal => centerLink t (d * x.val) ^ j := by
    unfold centerLink
    fun_prop
  exact hf.integrable_of_hasCompactSupport (.of_compactSpace _)

theorem one_sided_refCross (t : ℝ) (m : ℕ) (d : ℝ) (x : Signal) (ν : Population) :
    refCross t ((records m d).law x) ((records m d).population ν) =
      ∑ j ∈ Finset.range (m + 1),
        centerLink t (d * x.val) ^ j * centeredMoment t d j ν * m.choose j := by
  rw [refCross_symm, refCross_population]
  simp_rw [conditional_refCross, add_pow, one_pow, mul_one, mul_pow]
  rw [integral_finsetSum _ (fun j _ => ((centered_integrable t d j ν).mul_const _).mul_const _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_mul_const, mul_comm _ (centeredMoment _ _ _ ν)]
  rfl

theorem population_refCross (t : ℝ) (m : ℕ) (d : ℝ) (μ ν : Population) :
    refCross t ((records m d).population μ) ((records m d).population ν) =
      ∑ j ∈ Finset.range (m + 1),
        centeredMoment t d j μ * centeredMoment t d j ν * m.choose j := by
  rw [refCross_population]
  simp_rw [one_sided_refCross]
  rw [integral_finsetSum _ (fun j _ => ((centered_integrable t d j μ).mul_const _).mul_const _)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [integral_mul_const, integral_mul_const]
  rfl

theorem reference_expansion_at (t : ℝ) (m : ℕ) (d : ℝ) (μ ν : Population) :
    ((choice t).iid m).referenceDistance
        ((records m d).population μ) ((records m d).population ν) =
      ∑ j ∈ Finset.range (m + 1),
        m.choose j * (centeredMoment t d j μ - centeredMoment t d j ν) ^ 2 := by
  have hh (p q : ProbDist (Row m) ℝ) :
      ((choice t).iid m).referenceDistance p q =
        refCross t p p - 2 * refCross t p q + refCross t q q := by
    rw [ProbDist.referenceDistance, refCross, refCross, refCross, Finset.mul_sum,
      ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ => by ring
  rw [hh, population_refCross, population_refCross, population_refCross, Finset.mul_sum,
    ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl fun _ _ => by ring

end Rati.SLT.DiscountProbe.FreshPanel
