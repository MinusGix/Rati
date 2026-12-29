/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RateBudgets

/-! # Simultaneous optimality for an arbitrary family of priors

Compare every profile with one member of the family. The upper
constant for the confidence levels must be shared across all
members. The lower constants and the starting times may vary.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SingularLearningTheory

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}
variable {d : ∀ n, Y n → ProbDist Bool ℝ}
open Asymptotics ConfidenceRadius
variable {T F : ℕ → ℝ}
variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] {D : PricedChoice W}

variable {ι : Type*}
variable (h : ModerateTests P D.endpoint K T)
include h

theorem ModerateTests.family_rate_iff (B : ι → RiskProfile D K T) (j : ι) :
    (∃ d : ∀ n, Y n → ProbDist Bool ℝ, ∀ i, (B i).risk P d =O[atTop] (B i).optimum P) ↔
      ∃ c ≥ (1 : ℝ), ∀ i, (B j).level =O[atTop] (B i).level ∧
        (B i).level ≤ᶠ[atTop] (fun n => c * (B j).level n) := by
  constructor
  · rintro ⟨d, hd⟩
    obtain ⟨b, _, hb⟩ := (B j).miss_lower h (hd j)
    refine ⟨max (2 * b) 1, le_max_right _ _, fun i =>
      ⟨(B j).transfer_order h (B i) (hd j) (hd i), ?_⟩⟩
    have hh := (B i).forces_confidence h (hd i) (half_lt_self one_pos)
    filter_upwards [hb, hh, ((B j).moderate h.grows).grows.eventually (eventually_ge_atTop 0)]
      with n hn hm hp
    have he := exp_le_exp.mp (hn.trans hm)
    refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left _ _) hp)
    linarith only [he]
  rintro ⟨c, hc, hu⟩
  have hh := h.rate_budgets_iff (B j) B (fun i => (B i).optimum P)
  obtain ⟨d, _, hd⟩ := hh.mpr (by
    refine ⟨c, hc, fun i => ⟨isBigO_refl _ _, ?_, ?_⟩⟩
    · exact (((B i).order_iff h.grows ((B j).moderate h.grows)).mpr (hu i).1).trans_isTheta
        ((B i).own_rate h).symm
    exact ((B i).miss_le_rate h.grows (hu i).2).trans_isTheta ((B i).own_rate h).symm)
  exact ⟨d, hd⟩


theorem ModerateTests.finite_rate_iff [Finite ι] (B : ι → RiskProfile D K T) (j : ι) :
    (∃ d : ∀ n, Y n → ProbDist Bool ℝ, ∀ i, (B i).risk P d =O[atTop] (B i).optimum P) ↔
      ∀ i, (B j).level =Θ[atTop] (B i).level := by
  constructor
  · rintro ⟨d, hd⟩ i
    exact (h.joint_rate_iff _ _).mp ⟨d, hd j, hd i⟩
  intro hh
  apply (h.family_rate_iff B j).mpr
  choose c hc using fun i => (hh i).2.bound
  obtain ⟨M, hM⟩ := (Set.finite_range c).bddAbove
  refine ⟨max M 1, le_max_right _ _, fun i => ⟨(hh i).1, ?_⟩⟩
  filter_upwards [hc i, ((B j).moderate h.grows).grows.eventually (eventually_ge_atTop 0)]
    with n hn hp
  rw [Real.norm_of_nonneg hp] at hn
  have he : c i ≤ M := hM (Set.mem_range_self i)
  exact ((Real.le_norm_self _).trans hn).trans
    (mul_le_mul_of_nonneg_right (he.trans (le_max_left _ _)) hp)

end Rati.SLT.LawFamily
