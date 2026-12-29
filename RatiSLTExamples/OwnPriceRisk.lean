/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PosteriorPrediction

/-! # How much of its own risk can a fixed prior lose?

An intermediate atom makes the no-data benchmark nondegenerate.
The entire value of the data can then disappear repeatedly for
a single prior as soon as the all-priors criterion fails.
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
variable (S : Schedule) (ρ : ProbabilityMeasure Population)

theorem own_limit (hc : Tendsto C atTop atTop)
    (hp : (ρ : Measure Population).real {point high} ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    Tendsto (fun n => ownRelative S ρ n (C n)) atTop (𝓝 b) ↔
      Tendsto (clippedPrice S ρ C) atTop (𝓝 (4 * b)) := by
  rw [← posterior_limit S ρ hc hp.1]
  have ht := prior_baseline_limit S ρ hc hp.2
  constructor
  · intro hh
    rw [mul_comm _ b]
    refine (hh.mul ht).congr' ?_
    filter_upwards [ht.eventually (lt_mem_nhds hp.1)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  intro hh
  have he := hh.div ht hp.1.ne'
  rw [mul_div_cancel_left₀ _ hp.1.ne'] at he
  exact he

theorem own_zero_iff (hc : Tendsto C atTop atTop)
    (hp : (ρ : Measure Population).real {point high} ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => ownRelative S ρ n (C n)) atTop (𝓝 0) ↔
      ∀ ε > (0 : ℝ), Tendsto (fun n => (S.pooled n (point high)).chance
        (fun w => ε ≤ posteriorPrice S ρ C n w)) atTop (𝓝 0) := by
  rw [own_limit S ρ hc hp, mul_zero]
  exact ProbDist.clipped_zero_iff (z := posteriorPrice S ρ C)
    (Q := fun n => S.pooled n (point high)) (by norm_num : (0 : ℝ) < 4)
    (prediction.posteriorCost_nonneg S.pooledFamily _ hc)

theorem own_full_iff (hc : Tendsto C atTop atTop)
    (hp : (ρ : Measure Population).real {point high} ∈ Ioo (0 : ℝ) 1) :
    Tendsto (fun n => ownRelative S ρ n (C n)) atTop (𝓝 1) ↔
      ∀ ε > (0 : ℝ), Tendsto (fun n => (S.pooled n (point high)).chance
        (fun w => posteriorPrice S ρ C n w ≤ 4 - ε)) atTop (𝓝 0) := by
  rw [own_limit S ρ hc hp, mul_one]
  exact ProbDist.clipped_cap_iff (z := posteriorPrice S ρ C)
    (Q := fun n => S.pooled n (point high)) (by norm_num : (0 : ℝ) < 4)
    (prediction.posteriorCost_nonneg S.pooledFamily _ hc)

variable {S}

theorem own_full_subsequence (hc : Tendsto C atTop atTop) (h : ¬ EveryPrior S C)
    (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ ρ : ProbabilityMeasure Population, (ρ : Measure Population).real {point high} = a ∧
      ∃ u : ℕ → ℕ, Tendsto u atTop atTop ∧
        Tendsto (fun j => ownRelative S ρ (u j) (C (u j))) atTop (𝓝 1) := by
  obtain ⟨ρ, hρ, u, hu, ht⟩ := sharp_ceiling hc h ha
  have he := prior_baseline_limit S ρ hc (hρ.trans_lt ha.2)
  rw [hρ] at he
  have hh := ht.div (he.comp hu) ha.1.ne'
  rw [div_self ha.1.ne'] at hh
  exact ⟨ρ, hρ, u, hu, hh⟩

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
