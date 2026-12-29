/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MomentRadius
import RatiSLT.SignalReflection

/-! # When the next moment cannot reduce minimax error

For an odd score, learning an additional even moment has no
worst-case value. The same holds for an even score and a new odd
moment. The statement concerns population averages and allows any
continuous score of the given parity.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}
open MeasureTheory.LevyProkhorov
variable {g : Population → ℝ}
open Experiments
variable {R b : ℝ}
variable {f : Signal → ℝ}

/-- Reflecting and mixing a pair agreeing below k can force
agreement at order k without changing an opposite-parity contrast. -/
theorem MatchBelow.preserve_contrast (h : MatchBelow k μ ν) (hf : Continuous f)
    (hp : ∀ x, f (reflectSignal x) = (-1 : ℝ) ^ (k + 1) * f x) :
    ∃ α β, MatchBelow (k + 1) α β ∧
      populationMean f β - populationMean f α = populationMean f ν - populationMean f μ := by
  have hr (ρ : Population) : populationMean (f ∘ reflectSignal) ρ =
      (-1 : ℝ) ^ (k + 1) * populationMean f ρ := by
    simp only [populationMean, Function.comp_apply, hp, integral_const_mul]
  rcases Nat.even_or_odd k with he | ho
  · refine ⟨oddMix μ ν, oddMix ν μ, fun j hj => ?_, ?_⟩
    · rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hl
      · exact oddMix_even he μ ν
      rw [oddMix_moment, oddMix_moment, h j hl]
    rw [oddMix_mean hf, oddMix_mean hf, hr, hr, pow_succ, he.neg_one_pow]
    ring
  refine ⟨oddMix μ μ, oddMix ν ν, fun j hj => ?_, ?_⟩
  · rw [oddMix_moment, oddMix_moment]
    rcases (Nat.le_of_lt_succ hj).eq_or_lt with rfl | hl
    · rw [ho.neg_one_pow]
      ring
    rw [h j hl]
  rw [oddMix_mean hf, oddMix_mean hf, hr, hr, pow_succ, ho.neg_one_pow]
  ring

theorem parity_radius (hf : Continuous f)
    (hp : ∀ x, f (reflectSignal x) = (-1 : ℝ) ^ (k + 1) * f x) :
    decisionRadius (k + 1) (populationMean f) = decisionRadius k (populationMean f) := by
  have hg := continuous_populationMean hf
  refine le_antisymm (decisionRadius_antitone hg (Nat.le_succ k)) ?_
  obtain ⟨μ, ν, h, he⟩ := decisionRadius_attained k hg
  obtain ⟨α, β, hh, hx⟩ := h.preserve_contrast hf hp
  rw [he, ← hx]
  exact hh.le_radius hg

theorem power_parity_radius (j : ℕ) :
    decisionRadius (j + 1) (moment (j + 1)) = decisionRadius j (moment (j + 1)) :=
  parity_radius (continuous_power _) (fun x => by simp [power, reflectSignal, ← mul_pow])

end Rati.SLT.DiscountProbe.FreshPanel
