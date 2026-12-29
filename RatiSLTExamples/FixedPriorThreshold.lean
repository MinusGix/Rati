/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PriorRelativeRisk

/-! # The exact cutoff for all fixed prediction priors

An arbitrary schedule has a local test at the upper endpoint.
With bounded information per person this test depends only on
the first-order budget. The counterexamples attain any prescribed
fraction strictly between zero and one along late horizons.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped ENNReal Topology

variable {S : Schedule} {c α : ℝ} {k m : ℕ}
variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ}
variable {C : ℕ → ℝ}
variable {μ ν : Population} {r : ℝ}
open Asymptotics Panels Rati.Math
variable {a b u v : ℝ} {A B U V : ℕ → ℝ}
variable {ρ : ProbabilityMeasure Population}

theorem every_prior_local (S : Schedule) (hc : Tendsto C atTop atTop) :
    EveryPrior S C ↔ ∃ K > (0 : ℝ), ∀ᶠ n in atTop, ∀ μ,
      S.contrast n (point high) μ ≤ 1 → C n * unitLoss true μ ≤ K := by
  unfold EveryPrior
  simp_rw [prior_limit_iff S _ hc]
  exact prediction.all_priors_iff (P := S.pooledFamily) (N := S.people) (p := S.person)
    S.pooled_joint S.person_continuous S.person_affine prediction_affine hc

theorem every_prior_expensive (hi : BoundedInfo S) (hc : Tendsto C atTop atTop) :
    EveryPrior S C ↔ IsBoundedUnder (· ≤ ·) atTop (fun n => C n * S.orderScale 1 n) := by
  unfold EveryPrior
  simp_rw [prior_limit_iff S _ hc]
  exact hi.all_priors_iff rfl prediction_affine prediction_bound hc

/-- A single prior witnesses arbitrarily bad repeated losses, even if
each challenger in that prior carries only a tiny probability. -/
theorem sharp_ceiling (hc : Tendsto C atTop atTop) (h : ¬ EveryPrior S C)
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ : ProbabilityMeasure Population, (ρ : Measure Population).real {point high} = a ∧
      ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
        Tendsto (fun j => priorRelative S ρ (u j) (C (u j))) atTop (𝓝 a) := by
  have hn := mt (every_prior_local S hc).mpr h
  have he := prediction.unbounded_nearby (P := S.pooledFamily) (N := S.people) (p := S.person)
    S.pooled_joint S.person_affine prediction_affine hn
  obtain ⟨ρ, hρ, u, hu, ht⟩ := prediction.counterprior hc he ha
  refine ⟨ρ, hρ, u, hu, ?_⟩
  have hh := ht.div ((baseline_limit hc).comp hu) (by norm_num)
  rw [prediction_stake, mul_div_cancel_right₀ _ (by norm_num : (4 : ℝ) ≠ 0)] at hh
  simp_rw [prior_relative_eq]
  exact hh

theorem every_prior_or_sharp (S : Schedule) (hc : Tendsto C atTop atTop) :
    EveryPrior S C ∨ ∀ b < (1 : ℝ), ∃ ρ, ∃ᶠ n in atTop, b < priorRelative S ρ n (C n) := by
  by_cases h : EveryPrior S C
  · exact Or.inl h
  right
  intro b hb
  obtain ⟨a, h₁, h₂⟩ := exists_between (max_lt zero_lt_one hb)
  obtain ⟨ρ, _, u, hu, ht⟩ := sharp_ceiling hc h ⟨(max_lt_iff.mp h₁).1, h₂⟩
  refine ⟨ρ, ?_⟩
  intro hn
  obtain ⟨j, h₃, h₄⟩ := ((hu.eventually hn).and
    (ht.eventually (lt_mem_nhds (max_lt_iff.mp h₁).2))).exists
  exact h₃ h₄

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
