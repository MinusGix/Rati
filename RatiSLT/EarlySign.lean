/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OrderFloor

/-! # Using one early sign at every later horizon

The signed record coordinate has a known direction of response.
Its expected value at either endpoint controls its expectation
near that endpoint, even if all later records are empty.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
open Real BinaryEvidence TwoReports
variable {m k j q : ℕ} {d : ℝ}
variable {s : unitInterval} {x : Signal}
variable {w K : ℝ}
variable {i : ℕ}

/-- The sign is available in every history after period i.
Correct for a possible negative mismatch. -/
theorem Schedule.early_sign (S : Schedule) (hi : i < n) (hm : 0 < S.m i) (hN : 0 < S.N i) :
    ∃ z : S.Retained n → ℝ, (∀ w, |z w| ≤ 1) ∧
      ∀ μ, (S.pooled n μ).expect z = linkedMoment |S.d i| 1 μ := by
  let f (b : Bool) := if S.d i < 0 then -sign b else sign b
  have he (x : Signal) : (choice (S.d i * x.val)).expect f = tanh (|S.d i| * x.val) := by
    by_cases h : S.d i < 0
    · rw [abs_of_neg h, neg_mul, tanh_neg, ← expect_sign]
      simp [ProbDist.expect, f, h]
    rw [abs_of_nonneg (not_lt.mp h), ← expect_sign]
    simp [f, h]
  let j : Fin (S.N i) := ⟨0, hN⟩
  let k : Fin (S.m i) := ⟨0, hm⟩
  let g (w : Row (S.m i)) := f (w k)
  refine ⟨fun w => g (w ⟨i, hi⟩ j), fun w => ?_, fun μ => ?_⟩
  · have hb (b) : |f b| ≤ 1 := by cases b <;> unfold f <;> split <;> norm_num [sign]
    exact hb _
  apply (ProbDist.expect_pi_eval (fun l : Fin n => S.experiments l μ) ⟨i, hi⟩
    (fun w => g (w j))).trans
  apply (ProbDist.expect_pi_eval (fun _ : Fin (S.N i) => (records (S.m i) (S.d i)).population μ)
    j g).trans
  have hh (x : Signal) :
      ((records (S.m i) (S.d i)).law x).expect g = tanh (|S.d i| * x.val) :=
    (ProbDist.expect_pi_eval (fun _ : Fin (S.m i) => choice (S.d i * x.val)) k f).trans (he x)
  rw [population, average_expect]
  simp only [hh, linkedMoment, pow_one]

theorem linked_first_endpoints (hd : 0 ≤ d) (μ : Population) :
    tanh d - d * (1 - moment 1 μ) ≤ linkedMoment d 1 μ ∧
    tanh d - d * (1 + moment 1 μ) ≤ -linkedMoment d 1 μ := by
  have ht : Integrable (fun x : Signal => tanh (d * x.val)) (μ : Measure Signal) := by
    simpa only [pow_one] using linked_integrable d 1 μ
  have hp (x : Signal) : tanh d - d * (1 - power 1 x) ≤ tanh (d * x.val) := by
    have he : 0 ≤ d - d * x.val := by nlinarith only [hd, x.property.2]
    have hh := tanh_lipschitz (d * x.val) d
    rw [abs_of_nonneg he] at hh
    simp only [power, pow_one]
    linarith only [(abs_le.mp hh).2]
  have hn (x : Signal) : tanh d - d * (1 + power 1 x) ≤ -tanh (d * x.val) := by
    have he : 0 ≤ d * x.val - -d := by nlinarith only [hd, x.property.1]
    have hh := tanh_lipschitz (-d) (d * x.val)
    rw [abs_of_nonneg he, tanh_neg] at hh
    simp only [power, pow_one]
    linarith only [(abs_le.mp hh).2]
  have h₁ := power_integrable 1 μ
  have h₂ : Integrable (fun _ => (1 : ℝ)) (μ : Measure Signal) := integrable_const _
  have h₃ : Integrable (fun _ => tanh d) (μ : Measure Signal) := integrable_const _
  have hl := integral_mono (h₃.sub ((h₂.sub h₁).const_mul d)) ht hp
  have hu := integral_mono (h₃.sub ((h₂.add h₁).const_mul d)) ht.neg hn
  erw [integral_sub h₃ ((h₂.sub h₁).const_mul d), integral_const_mul, integral_sub h₂ h₁] at hl
  erw [integral_sub h₃ ((h₂.add h₁).const_mul d), integral_const_mul, integral_add h₂ h₁,
    integral_neg] at hu
  simpa only [integral_const, probReal_univ, one_smul, linkedMoment, moment, populationMean,
    pow_one] using And.intro hl hu

end Rati.SLT.DiscountProbe.FreshPanel
