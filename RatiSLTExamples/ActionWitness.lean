/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DiffuseActions
import RatiSLT.TwoReportGates

/-! # Why a witness may need as many truths as actions

Each action is ruled out by a different value of the second
moment. A single population rules out at most one action. One
sign from each person gives exactly the same data at the b
symmetric alternatives, at every horizon and attenuation.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.Exclusion
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports
open scoped ENNReal Topology

variable {b k j : ℕ} {μ ν : Population} {S : Schedule}

def loss (μ : Population) (a : Fin b) :=
  max 0 (1 - 2 * |(b : ℝ) * moment 2 μ - a.val|)

theorem loss_continuous (a : Fin b) : Continuous (fun μ => loss μ a) := by
  have hc := continuous_moment 2
  unfold loss
  fun_prop

theorem loss_nonneg (μ : Population) (a : Fin b) : 0 ≤ loss μ a :=
  le_max_left _ _

theorem loss_le (μ : Population) (a : Fin b) : loss μ a ≤ 1 :=
  max_le zero_le_one (sub_le_self _ (by positivity))

private theorem nearby {a : Fin b} (h : loss μ a ≠ 0) :
    |(b : ℝ) * moment 2 μ - a.val| < 1/2 := by
  have hp := (lt_max_iff.mp (lt_of_le_of_ne' (loss_nonneg _ _) h)).resolve_left
    (lt_irrefl _)
  linarith

theorem unique_exclusion {a c : Fin b} (ha : loss μ a ≠ 0)
    (hc : loss μ c ≠ 0) : a = c := by
  obtain ⟨ha₁, ha₂⟩ := abs_lt.mp (nearby ha)
  obtain ⟨hc₁, hc₂⟩ := abs_lt.mp (nearby hc)
  have hl : a.val < c.val + 1 := by
    exact_mod_cast (show (a.val : ℝ) < c.val + 1 by linarith)
  have hr : c.val < a.val + 1 := by
    exact_mod_cast (show (c.val : ℝ) < a.val + 1 by linarith)
  exact Fin.ext (by omega)

/-- This is uniform over all lists of fewer than b populations.
The action does not require any data once the list is known. -/
theorem small_list (hk : k < b) (z : Fin k → Population) :
    ∃ a : Fin b, ∀ i, loss (z i) a = 0 := by
  by_contra! h
  choose i hi using h
  have hin : Function.Injective i := by
    intro a c he
    apply unique_exclusion (hi a)
    rw [he]
    exact hi c
  have ht := Fintype.card_le_of_injective i hin
  simp only [Fintype.card_fin] at ht
  exact hk.not_ge ht

def weight (a : Fin b) : unitInterval :=
  ⟨(a.val : ℝ) / b, by positivity,
    (div_le_one (by exact_mod_cast Nat.zero_lt_of_lt a.isLt : (0 : ℝ) < b)).mpr
      (by exact_mod_cast a.isLt.le)⟩

def world (a : Fin b) := path neutral extremes (weight a)

theorem world_second (a : Fin b) : (b : ℝ) * moment 2 (world a) = a.val := by
  have hn : moment 2 neutral = 0 := by
    simp [neutral, zeroSignal, moment, populationMean, power]
  have hp : (0 : ℝ) < b := by exact_mod_cast Nat.zero_lt_of_lt a.isLt
  rw [world, path_moment, hn, extremes_second, mul_zero, zero_add, mul_one]
  exact mul_div_cancel₀ _ hp.ne'

theorem world_odd (a : Fin b) (hj : Odd j) : moment j (world a) = 0 := by
  have hn : moment j neutral = 0 := by
    simp [neutral, zeroSignal, moment, populationMean, power, zero_pow hj.pos.ne']
  have he : moment j extremes = 0 := by
    rw [extremes, moment,
      populationMean_mix _ _ _ _ _ (power_integrable _ _) (power_integrable _ _)]
    simp [populationMean, point, high, low, power, hj.neg_one_pow]
  rw [world, path_moment, hn, he, mul_zero, mul_zero, zero_add]

theorem loss_world (a c : Fin b) : loss (world a) c = if a = c then 1 else 0 := by
  have ha : loss (world a) a = 1 := by simp [loss, world_second]
  split
  · subst c
    exact ha
  rename_i h
  by_contra hn
  exact h (unique_exclusion (ha.trans_ne one_ne_zero) hn)

theorem all_rules [NeZero b] (hm : ∀ i, S.m i = 1) (n : ℕ)
    (d : S.Retained n → Fin b) :
    (S.pooledFamily n).policyRisk (listPrior (world (b := b)) : Measure Population)
      loss d = (b : ℝ)⁻¹ := by
  have h (a : Fin b) : (S.pooledFamily n).law (world a) = S.pooled n (world (0 : Fin b)) :=
    pooled_single_law hm (fun _ hj => (world_odd a hj).trans (world_odd _ hj).symm) n
  have hl (c : Fin b) : ∑ a : Fin b, loss (world a) c = 1 := by simp [loss_world]
  simpa only [Fintype.card_fin, mul_one] using
    constant_list_risk (S.pooledFamily n) h hl d

theorem small_prior [NeZero b] (hk : k < b) (z : Fin k → Population)
    {π : Measure Population} [IsProbabilityMeasure π] (h : ∀ᵐ μ ∂π, μ ∈ range z)
    (S : Schedule) (n : ℕ) :
    (S.pooledFamily n).optimalRisk π (loss (b := b)) = 0 := by
  obtain ⟨a, ha⟩ := small_list hk z
  apply le_antisymm _ ((S.pooledFamily n).policyRisk_nonneg loss_nonneg _)
  refine ((S.pooledFamily n).optimalRisk_le (.of_continuous loss_continuous loss_nonneg)
    (fun _ => a)).trans_eq ?_
  rw [policyRisk, ← integral_zero (μ := π) (G := ℝ)]
  apply integral_congr_ae
  filter_upwards [h] with μ hμ
  obtain ⟨i, rfl⟩ := hμ
  exact (ProbDist.expect_const _ _).trans (ha i)

theorem full_prior [NeZero b] (hm : ∀ i, S.m i = 1) (n : ℕ) :
    (S.pooledFamily n).optimalRisk (listPrior (world (b := b)) : Measure Population)
      (loss (b := b)) = (b : ℝ)⁻¹ :=
  all_rules hm n _

end Rati.SLT.DiscountProbe.FreshPanel.Exclusion
