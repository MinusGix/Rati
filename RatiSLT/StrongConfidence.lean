/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FamilyAllowance

/-! # Faster misses than every fixed power force a strict rate loss

If a rule misses the endpoint with probability at most exp(-c U)
eventually for each fixed c, the ratio of its regret to the Bayes
risk tends to infinity. This applies even to randomized rules.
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
variable (h : ModerateTests P D.endpoint K T) {E H : ℕ → ℝ}
include h

theorem optimum_pos : ∀ᶠ n in atTop, 0 < A.optimum P n := by
  obtain ⟨b, hb, hh⟩ := (A.own_rate h).2.exists_pos
  filter_upwards [hh.bound, rate_pos h.grows A.grows A.learns] with n hn hp
  have he : 0 < ‖A.ownRate n‖ := norm_pos_iff.mpr hp.ne'
  have hm := pos_of_mul_pos_right (he.trans_le hn) hb.le
  rw [optimum, Real.norm_of_nonneg ((P n).optimalRisk_nonneg (D.bounded _) _)] at hm
  exact hm

theorem penalty_of_small (hh : A.optimum P =o[atTop] A.risk P d) :
    Tendsto (fun n => A.risk P d n / A.optimum P n) atTop atTop := by
  refine tendsto_atTop.2 fun b => ?_
  have he : 0 < |b| + 1 := by positivity
  filter_upwards [A.optimum_pos h, hh.def (inv_pos.mpr he)] with n hp hn
  rw [Real.norm_of_nonneg hp.le, risk, Real.norm_of_nonneg (D.ruleRisk_nonneg _ _ _ _),
    ← div_eq_inv_mul, le_div_iff₀' he] at hn
  rw [le_div_iff₀ hp]
  exact (mul_le_mul_of_nonneg_right ((le_abs_self b).trans (lt_add_one _).le) hp.le).trans hn

theorem penalty_of_confidence
    (hh : ∀ c > (0 : ℝ), Confident P D.endpoint (fun n => c * A.level n) d) :
    Tendsto (fun n => A.risk P d n / A.optimum P n) atTop atTop := by
  let q := fun n => 1 - (P n).uptake (d n) D.endpoint
  have hu := A.moderate h.grows
  have hv := hu.clipped_level h.grows (q := q) (hh _ (half_pos one_pos))
  have hd : Confident P D.endpoint (fun n => 1 * clipped A.level q n) d := by
    filter_upwards with n
    rw [one_mul, exp_clipped]
    exact le_max_left _ _
  have he : A.level =o[atTop] clipped A.level q := by
    refine IsLittleO.of_bound fun ε hε => ?_
    filter_upwards [hh _ (inv_pos.mpr hε),
      hu.grows.eventually (eventually_ge_atTop (ε⁻¹)),
      hv.grows.eventually (eventually_ge_atTop 0)] with n hn hm hp
    have h₀ := (inv_pos.mpr hε).le.trans hm
    rw [Real.norm_of_nonneg h₀, Real.norm_of_nonneg hp, ← inv_mul_le_iff₀ hε,
      ← neg_le_neg_iff, ← exp_le_exp, exp_clipped]
    refine max_le hn (exp_le_exp.mpr (neg_le_neg ?_))
    rw [sq]
    exact mul_le_mul_of_nonneg_right hm h₀
  apply A.penalty_of_small h
  refine (A.own_rate h).trans_isLittleO (IsLittleO.trans_isBigO ?_ (A.cost_le_risk h hv one_pos hd))
  exact (isBigO_refl _ _).mul_isLittleO (he.rpow (half_pos A.positive)
    (hv.grows.eventually (eventually_ge_atTop 0)))

end RiskProfile

end Rati.SLT.LawFamily
