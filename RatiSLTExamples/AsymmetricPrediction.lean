/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledPolynomial
import RatiSLT.TwoReportGates
import RatiSLTExamples.RetainedPanels

/-! # An arbitrarily small cost asymmetry changes the data requirement

Choose +1 or -1 as a prediction for the reward of the next person.
Charge squared error with a multiplier c > 0 on positive predictions.
At c = 1 only the mean matters. Every other c also requires the
second moment, even when c is arbitrarily close to one.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}

def price (c : ℝ) (a : Bool) := if a then c else 1

def reward (c : ℝ) (a : Bool) : Polynomial ℝ :=
  C (-price c a) + C (2 * sign a * price c a) * X + C (-price c a) * X ^ 2

def utility (c : ℝ) := polynomialUtility (reward c)

theorem reward_eval (c x : ℝ) (a : Bool) :
    (reward c a).eval x = -price c a * (x - sign a) ^ 2 := by
  cases a <;> simp [reward, sign] <;> ring

theorem utility_eq (c : ℝ) (μ : Population) (a : Bool) :
    utility c μ a = ∫ x : Signal, -price c a * (x.val - sign a) ^ 2 ∂(μ : Measure Signal) := by
  simp only [utility, polynomialUtility, polynomialAverage, populationMean, reward_eval]

theorem utility_point (c : ℝ) (x : Signal) (a : Bool) :
    utility c (point x) a = -price c a * (x.val - sign a) ^ 2 := by
  rw [utility_eq, point]
  exact integral_dirac _ _

theorem essential (hc : 0 < c) (a : Bool) : Essential (utility c) a := by
  cases a
  · apply essential_of_strict (x := point low)
    intro b h
    cases b
    · contradiction
    norm_num [utility_point, low, sign, price]
    linarith
  apply essential_of_strict (x := point high)
  intro b h
  cases b
  · norm_num [utility_point, high, sign, price]
  contradiction

theorem relevant (hc : 0 < c) :
    RelevantDegree (reward c) k ↔ k = 1 ∨ k = 2 ∧ c ≠ 1 := by
  have he (a) : (reward c a).coeff k =
      (if k = 0 then -price c a else 0) + (2 * sign a * price c a) * (if 1 = k then 1 else 0)
        + -price c a * (if k = 2 then 1 else 0) := by
    simp only [reward, coeff_add, coeff_C, coeff_C_mul, coeff_X, coeff_X_pow]
  constructor
  · rintro ⟨hk, a, _, b, _, h⟩
    rw [he, he] at h
    by_cases h₁ : k = 1
    · exact Or.inl h₁
    right
    by_cases h₂ : k = 2
    · refine ⟨h₂, fun e => ?_⟩
      simp [h₂, price, e] at h
    simp [hk.ne', Ne.symm h₁, h₂] at h
  rintro (h | ⟨h, hn⟩)
  · refine ⟨by omega, true, essential hc _, false, essential hc _, ?_⟩
    rw [he, he]
    norm_num [h, sign, price]
    linarith
  refine ⟨by omega, true, essential hc _, false, essential hc _, ?_⟩
  rw [he, he]
  simpa [h, sign, price] using hn

theorem threshold (hs : Vanishing S) (hc : 0 < c) :
    (∃ R, ActsUniformly S.pooled (actionRegret (utility c)) R) ↔
      Pooled S 1 ∧ (c = 1 ∨ Pooled S 2) := by
  rw [utility, pooled_polynomial_regret hs]
  simp_rw [relevant hc]
  constructor
  · intro h
    exact ⟨h _ (Or.inl rfl), or_iff_not_imp_left.mpr fun hn => h _ (Or.inr ⟨rfl, hn⟩)⟩
  rintro ⟨h₁, h₂⟩ k (rfl | ⟨rfl, hn⟩)
  · exact h₁
  exact h₂.resolve_left hn

theorem equal_cost (ha : 0 < α) (m : ℕ) :
    (∃ R, ActsUniformly (successivePowers m α).pooled (actionRegret (utility 1)) R) ↔
      1 ≤ m ∧ α ≤ 1/2 := by
  rw [threshold (successivePowers_vanish _ ha) one_pos, successivePowers_order]
  simp [width_odd (by decide : Odd 1)]

theorem unequal_cost (ha : 0 < α) (m : ℕ) (hc : 0 < c) (hn : c ≠ 1) :
    (∃ R, ActsUniformly (successivePowers m α).pooled (actionRegret (utility c)) R) ↔
      2 ≤ m ∧ α ≤ 1/4 := by
  rw [threshold (successivePowers_vanish _ ha) hc, or_iff_right hn, successivePowers_order,
    successivePowers_order, width_odd (by decide), width_even (by decide)]
  norm_num
  constructor
  · rintro ⟨_, h, h'⟩
    exact ⟨h, by linarith⟩
  rintro ⟨h, h'⟩
  exact ⟨⟨by omega, by linarith⟩, h, by linarith⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
