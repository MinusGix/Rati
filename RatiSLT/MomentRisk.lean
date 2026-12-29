/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PanelMinimax
import RatiSLT.ParityRadius
import RatiSLT.PolynomialRisk

/-! # Exact costs of the first two unobserved moments

The leading coefficient of a degree-k polynomial determines the
limiting minimax risk of its average when the first k-1 moments
are estimable but records stop there. For a pure power, the same
answer holds when only the first k-2 moments are estimable.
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
open Polynomial

theorem polynomial_minimax (hs : Vanishing S) (hk : 0 < k)
    (ha : ∀ j, 0 < j → j < k → Available S j) (hm : ∀ᶠ i in atTop, S.m i < k)
    {P : ℝ[X]} (hp : P.degree ≤ k) :
    Tendsto (S.minimax (populationMean (fun x => P.eval x.val))) atTop
      (𝓝 (P.coeff k ^ 2 / 4 ^ (k - 1))) := by
  have hf : Continuous fun x : Signal => P.eval x.val := P.continuous.comp continuous_subtype_val
  have ht := minimax_limit hs (continuous_populationMean hf) hk ha hm
  rw [polynomial_radius hk hp, div_pow, sq_abs, pow_right_comm (2 : ℝ),
    show (2 : ℝ) ^ 2 = 4 by norm_num] at ht
  exact ht

theorem moment_radius_pred (hk : 0 < k) :
    decisionRadius (k - 1) (moment k) = 1 / 2 ^ (k - 1) := by
  obtain ⟨j, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk.ne'
  rw [Nat.succ_sub_one, ← power_parity_radius, moment_radius hk, Nat.succ_sub_one]

/-- Holding the information in the first k-2 moments fixed, there
is no need to know whether the learner can also estimate order k-1.
Enough data for order k changes the answer. -/
theorem moment_minimax (hs : Vanishing S) (hk : 0 < k)
    (ha : ∀ j, 0 < j → j < k - 1 → Available S j) (hm : ∀ᶠ i in atTop, S.m i < k) :
    Tendsto (S.minimax (moment k)) atTop (𝓝 (1 / 4 ^ (k - 1))) := by
  have ht := minimax_between hs (continuous_moment k) hk ha hm
    ((moment_radius_pred hk).trans (moment_radius hk).symm)
  rw [moment_radius hk, div_pow, one_pow, pow_right_comm (2 : ℝ),
    show (2 : ℝ) ^ 2 = 4 by norm_num] at ht
  exact ht

/-- A fixed diffuse prior can force any strictly smaller risk
floor. This direction does not require sufficiently many people. -/
theorem moment_diffuse_floor (hs : Vanishing S) (hk : 0 < k)
    (hm : ∀ᶠ i in atTop, S.m i < k) (hb : b < 1 / 4 ^ (k - 1)) :
    ∃ π : ProbabilityMeasure Population, NullSingletonClass (π : Measure Population) ∧
      ∀ᶠ i in atTop, b ≤ (S.family i).bayesLoss (π : Measure Population) (moment k) := by
  obtain ⟨μ, ν, h, he⟩ := decisionRadius_attained k (continuous_moment k)
  rw [moment_radius hk] at he
  have hp : 0 < (moment k ν - moment k μ) / 2 := by rw [← he]; positivity
  have hu : b < (moment k ν - moment k μ) ^ 2 / 4 := by
    rw [show (moment k ν - moment k μ) ^ 2 / 4 = ((moment k ν - moment k μ) / 2) ^ 2 by ring,
      ← he, div_pow, one_pow, pow_right_comm (2 : ℝ),
      show (2 : ℝ) ^ 2 = 4 by norm_num]
    exact hb
  obtain ⟨π, hπ, ht⟩ := h.short_risk hk hs (continuous_moment k) (by linarith) hu
  exact ⟨π, hπ, (ht.and hm).mono fun _ h => h.1 h.2⟩

end Rati.SLT.DiscountProbe.FreshPanel
