/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.FixedPriorThreshold
import RatiSLTExamples.SignValue

/-! # Reflection at a fixed prior

The price may alternate between very large and very small.
Only two fixed priors are ever needed for the comparison with
a consistently expensive upper prediction.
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

def mirrorPrior (ρ : ProbabilityMeasure Population) : ProbabilityMeasure Population :=
  ρ.map mirrorPopulation

theorem mirror_measurable : Measurable mirrorPopulation :=
  (ProbabilityMeasure.continuous_map continuous_reflectSignal).measurable

@[simp] theorem mirror_twice (μ : Population) : mirrorPopulation (mirrorPopulation μ) = μ := by
  apply population_ext
  intro j
  rw [mirror_moment, mirror_moment, ← mul_assoc, ← mul_pow]
  norm_num

@[simp] theorem prior_twice (ρ : ProbabilityMeasure Population) :
    mirrorPrior (mirrorPrior ρ) = ρ := by
  apply ProbabilityMeasure.toMeasure_injective
  rw [mirrorPrior, mirrorPrior, ProbabilityMeasure.toMeasure_map, ProbabilityMeasure.toMeasure_map,
    Measure.map_map mirror_measurable mirror_measurable,
    show mirrorPopulation ∘ mirrorPopulation = id from funext mirror_twice, Measure.map_id]

theorem prior_flip_le (S : Schedule) (ρ : ProbabilityMeasure Population) (n : ℕ) (hc : 0 < c) :
    priorRelative S ρ n c ≤ priorRelative S (mirrorPrior ρ) n c⁻¹ := by
  have he : baseline c = c * baseline c⁻¹ := by
    rw [← baseline_zero S hc, ← baseline_zero S (inv_pos.mpr hc)]
    exact reflected_risk S 0 hc
  have hh := optimalRisk_transport (P := S.pooledFamily n) (Q := S.pooledFamily n)
    (bounded_regret (utility_continuous c)) (bounded_regret (utility_continuous c⁻¹))
    mirror_measurable (flipHistory S n) Bool.not (reflected_history S n)
    (fun μ b => (reflected_regret hc μ b).le) ρ
  rw [priorRelative, priorRelative]
  exact (div_le_div_of_nonneg_right hh (baseline_pos hc).le).trans_eq
    (by rw [he, mul_div_mul_left _ _ hc.ne']; rfl)

theorem prior_flip (S : Schedule) (ρ : ProbabilityMeasure Population) (n : ℕ) (hc : 0 < c) :
    priorRelative S ρ n c = priorRelative S (mirrorPrior ρ) n c⁻¹ := by
  apply le_antisymm (prior_flip_le S ρ n hc)
  have hh := prior_flip_le S (mirrorPrior ρ) n (inv_pos.mpr hc)
  rwa [prior_twice, inv_inv] at hh

theorem EveryPrior.switch (h : EveryPrior S C) (hc : ∀ᶠ n in atTop, 0 < C n)
    (he : ∀ᶠ n in atTop, A n = C n ∨ A n = (C n)⁻¹) :
    EveryPrior S A := by
  intro ρ
  have hu := (h ρ).max (h (mirrorPrior ρ))
  rw [max_self] at hu
  refine squeeze_zero' ?_ ?_ hu
  · filter_upwards [hc, he] with n hn ht
    apply prior_relative_nonneg
    rcases ht with h₁ | h₁ <;> rw [h₁]
    · exact hn
    exact inv_pos.mpr hn
  filter_upwards [hc, he] with n hn ht
  rcases ht with h₁ | h₁
  · rw [h₁]
    exact le_max_left _ _
  rw [h₁, prior_flip S ρ n (inv_pos.mpr hn), inv_inv]
  exact le_max_right _ _

theorem every_prior_ratio (S : Schedule) (hc : ∀ᶠ n in atTop, 0 < C n) :
    EveryPrior S C ↔ EveryPrior S (fun n => priceRatio (C n)) := by
  constructor
  · intro h
    exact h.switch hc (.of_forall fun n => max_choice _ _)
  intro h
  refine h.switch (hc.mono fun n hn => zero_lt_one.trans_le (one_le_priceRatio hn)) ?_
  filter_upwards with n
  rcases max_choice (C n) (C n)⁻¹ with he | he
  · exact Or.inl he.symm
  exact Or.inr (by rw [priceRatio, he, inv_inv])

theorem every_prior_extreme (hi : BoundedInfo S) (hc : ∀ᶠ n in atTop, 0 < C n)
    (ht : Tendsto (fun n => priceRatio (C n)) atTop atTop) :
    EveryPrior S C ↔ IsBoundedUnder (· ≤ ·) atTop
      (fun n => priceRatio (C n) * S.orderScale 1 n) :=
  (every_prior_ratio S hc).trans (every_prior_expensive hi ht)

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
