/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RateTransfer

/-! # Achieving the transfer bound with one deterministic rule

If the test's confidence level dominates the one chosen for this
prior, both the missed endpoint cost and the blind boundary cost
are controlled by the prior's own optimal rate. The third term,
the cost on alternatives, can be much larger.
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

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W] in
theorem own_le_cost (ht : Tendsto T atTop atTop) (hu : Moderate T U)
    (ha : A.level ≤ᶠ[atTop] U) :
    A.ownRate =O[atTop] A.atLevel U := by
  refine (cost_order ht A.grows (A.moderate ht) hu A.positive A.index).mpr
    (IsBigO.of_bound 1 ?_)
  filter_upwards [ha, (A.moderate ht).grows.eventually (eventually_ge_atTop 0)]
    with n hn hp
  rw [one_mul, Real.norm_of_nonneg hp, Real.norm_of_nonneg (hp.trans hn)]
  exact hn

omit [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W] in
theorem miss_le_rate (ht : Tendsto T atTop atTop) (ha : A.level ≤ᶠ[atTop] U) :
    (fun n => exp (-U n)) =O[atTop] A.ownRate := by
  refine IsBigO.of_bound 1 ?_
  filter_upwards [ha, (A.moderate ht).grows.eventually (eventually_ge_atTop 1),
    exp_budget (l := A.power) (m := A.index) ht A.grows,
    rate_pos ht A.grows A.learns] with n hn hp hh h₁
  unfold ownRate
  rw [Real.norm_of_nonneg (exp_pos _).le, Real.norm_of_nonneg h₁.le, one_mul]
  refine (exp_le_exp.mpr (neg_le_neg hn)).trans ?_
  change exp (-A.level n) = _ at hh
  rw [hh]
  exact le_mul_of_one_le_right (hh ▸ (exp_pos _).le)
    (Real.one_le_rpow hp (half_pos A.positive).le)

theorem risk_upper (hd : Confident P D.endpoint U d)
    (he : (fun n => exp (-U n)) =O[atTop] F) (ho : A.ownRate =O[atTop] F)
    (hb : (fun n => A.price n * D.weightedUse (P n) (A.prior : Measure W) (d n))
      =O[atTop] F) :
    A.risk P d =O[atTop] F := by
  have hm : (fun n => D.missedEndpoint (P n) (A.prior : Measure W) (d n)) =O[atTop] F := by
    refine IsBigO.trans (IsBigO.of_bound
      ((A.prior : Measure W).real {D.endpoint} * D.safe D.endpoint) ?_) he
    filter_upwards [hd] with n hn
    rw [Real.norm_of_nonneg (D.missedEndpoint_nonneg _ _ _), Real.norm_of_nonneg (exp_pos _).le]
    exact mul_le_mul_of_nonneg_left hn (mul_pos A.atom D.safe_pos).le
  have h := (hm.add hb).add (A.boundary.isBigO.trans ho)
  refine IsBigO.trans (IsBigO.of_bound 1 ?_) h
  filter_upwards [A.grows.eventually (eventually_ge_atTop 0)] with n hn
  unfold risk
  rw [Real.norm_of_nonneg (D.ruleRisk_nonneg _ _ _ _), one_mul]
  refine (D.rule_upper _ _ _ _).trans (le_trans ?_ (Real.le_norm_self _))
  exact add_le_add le_rfl (D.blindTail_antitone _ (half_le_self hn))

end RiskProfile

end Rati.SLT.LawFamily
