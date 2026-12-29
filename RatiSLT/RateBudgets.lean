/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SharedRate
import RatiSLT.OptimalMiss

/-! # Sharp budgets for transferring a Bayes rate to other priors

One reference problem must be solved at its Bayes rate. Every
other budget has to cover three terms, namely that problem's
Bayes regret, its cost at the reference confidence level, and a
common lower bound on the endpoint error probability.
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

theorem RiskProfile.miss_order (B : RiskProfile D K T)
    (hm : ∀ᶠ n in atTop, exp (-U n) ≤ 1 - (P n).uptake (d n) D.endpoint) :
    (fun n => exp (-U n)) =O[atTop] B.risk P d := by
  have hp := mul_pos B.atom D.safe_pos
  refine IsBigO.of_bound ((B.prior : Measure W).real {D.endpoint} * D.safe D.endpoint)⁻¹ ?_
  filter_upwards [hm] with n hn
  unfold RiskProfile.risk
  rw [Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg (D.ruleRisk_nonneg _ _ _ _),
    ← div_eq_inv_mul, le_div_iff₀' hp]
  exact (mul_le_mul_of_nonneg_left hn hp.le).trans (D.missedEndpoint_le _ _ _ _)

variable (h : ModerateTests P D.endpoint K T)
include h

theorem ModerateTests.rate_budgets_iff (A : RiskProfile D K T)
    (B : ι → RiskProfile D K T) (F : ι → ℕ → ℝ) :
    (∃ d : ∀ n, Y n → ProbDist Bool ℝ,
        A.risk P d =O[atTop] A.optimum P ∧ ∀ i, (B i).risk P d =O[atTop] F i) ↔
      ∃ c ≥ (1 : ℝ), ∀ i,
        (B i).optimum P =O[atTop] F i ∧ (B i).atLevel A.level =O[atTop] F i ∧
        (fun n => exp (-(c * A.level n))) =O[atTop] F i := by
  have hu := A.moderate h.grows
  constructor
  · rintro ⟨d, ha, hb⟩
    obtain ⟨b, _, hm⟩ := A.miss_lower h ha
    have hm' : ∀ᶠ n in atTop,
        exp (-(max b 1 * A.level n)) ≤ 1 - (P n).uptake (d n) D.endpoint := by
      filter_upwards [hm, hu.grows.eventually (eventually_ge_atTop 0)] with n hn hp
      exact le_trans (exp_le_exp.mpr (neg_le_neg
        (mul_le_mul_of_nonneg_right (le_max_left _ _) hp))) hn
    refine ⟨max b 1, le_max_right _ _, fun i => ?_⟩
    exact ⟨((B i).own_rate h).trans_isBigO (((B i).own_le h d).trans (hb i)),
      (A.transfer_lower h (B i) ha).trans (hb i), ((B i).miss_order hm').trans (hb i)⟩
  rintro ⟨c, hc, hb⟩
  obtain ⟨f, _, hf⟩ := h.budget_rule hu (one_pos.trans_le hc)
  have ha : A.level ≤ᶠ[atTop] (fun n => c * A.level n) :=
    (hu.grows.eventually (eventually_ge_atTop 0)).mono fun _ hn =>
      le_mul_of_one_le_left hn hc
  refine ⟨fun n y => ProbDist.dirac (f n y),
    (hf A A.ownRate (A.miss_le_rate h.grows ha) (isBigO_refl _ _) (isBigO_refl _ _)).trans_isTheta
      (A.own_rate h).symm, fun i => ?_⟩
  obtain ⟨ho, hx, he⟩ := hb i
  exact hf _ _ he (((B i).own_rate h).symm.trans_isBigO ho) hx

theorem ModerateTests.transfer_iff (A B : RiskProfile D K T) (F : ℕ → ℝ) :
    (∃ d : ∀ n, Y n → ProbDist Bool ℝ,
        A.risk P d =O[atTop] A.optimum P ∧ B.risk P d =O[atTop] F) ↔
      B.optimum P =O[atTop] F ∧ B.atLevel A.level =O[atTop] F ∧
      ∃ c ≥ (1 : ℝ), (fun n => exp (-(c * A.level n))) =O[atTop] F := by
  have hh := h.rate_budgets_iff A (fun _ : Unit => B) (fun _ => F)
  simp only [forall_const] at hh
  rw [hh]
  exact ⟨fun ⟨c, hc, h₀, hx, he⟩ => ⟨h₀, hx, c, hc, he⟩,
    fun ⟨h₀, hx, c, hc, he⟩ => ⟨c, hc, h₀, hx, he⟩⟩

end Rati.SLT.LawFamily
