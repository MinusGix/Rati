/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RateTransfer
import RatiSLT.ConfidenceFloor

/-! # A two-sided miss bound for every rate-optimal rule

The endpoint miss probability must be small because of the atom.
It also cannot be too small, since then the cost on alternatives
would exceed the allowed regret.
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

namespace RiskProfile

variable (A : RiskProfile D K T)
variable (h : ModerateTests P D.endpoint K T)
    (ho : A.risk P d =O[atTop] A.optimum P)
include h ho

theorem miss_lower :
    ∃ b > (0 : ℝ), ∀ᶠ n in atTop, exp (-(b * A.level n)) ≤ 1 - (P n).uptake (d n) D.endpoint := by
  let q := fun n => 1 - (P n).uptake (d n) D.endpoint
  have hu := A.moderate h.grows
  have hv := hu.clipped_level h.grows (q := q) (A.forces_confidence h ho (half_lt_self one_pos))
  have hd : Confident P D.endpoint (fun n => 1 * clipped A.level q n) d := by
    filter_upwards with n
    rw [one_mul, exp_clipped]
    exact le_max_left _ _
  refine miss_floor hu.grows ((A.order_iff h.grows hv).mp ?_)
  exact ((A.cost_le_risk h hv one_pos hd).trans ho).trans_isTheta (A.own_rate h)

theorem log_miss :
    (fun n => -Real.log (1 - (P n).uptake (d n) D.endpoint)) =Θ[atTop] A.level := by
  obtain ⟨b, hb, hh⟩ := A.miss_lower h ho
  have he := A.forces_confidence h ho (half_lt_self one_pos)
  have hu := (A.moderate h.grows).grows.eventually (eventually_ge_atTop 0)
  have hm : ∀ᶠ n in atTop, -Real.log (1 - (P n).uptake (d n) D.endpoint) ∈
      Icc (1 / 2 * A.level n) (b * A.level n) := by
    filter_upwards [hh, he] with n hl hu
    have h₁ := Real.log_le_log ((exp_pos _).trans_le hl) hu
    have h₂ := Real.log_le_log (exp_pos _) hl
    rw [Real.log_exp] at h₁ h₂
    constructor <;> linarith only [h₁, h₂]
  refine ⟨IsBigO.of_bound b ?_, IsBigO.of_bound 2 ?_⟩
  all_goals
    filter_upwards [hu, hm] with n hn hp
    rw [Real.norm_of_nonneg hn, Real.norm_of_nonneg
      ((mul_nonneg (half_pos one_pos).le hn).trans hp.1)]
    linarith only [hp.1, hp.2]

end RiskProfile

end Rati.SLT.LawFamily
