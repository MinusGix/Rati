/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RateFamilies
import RatiSLT.AllowanceScale

/-! # A slowly relaxed Bayes rate still forces high confidence

Multiplying the Bayes rate by its confidence level costs at
most another power of that level. The resulting regret is
still smaller than exp(-c U) for each c strictly below one.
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

theorem level_over_miss {c : ℝ} (hc : c < 1) :
    (fun n => A.level n * A.optimum P n) =o[atTop] (fun n => exp (-(c * A.level n))) := by
  have hu := (A.moderate h.grows).grows
  have hh := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero (A.power / 2 + 1) _
    (sub_pos.mpr hc)).comp hu
  refine ((isBigO_refl _ _).mul (A.own_rate h).1).trans_isLittleO ?_
  refine (isLittleO_iff_tendsto' (.of_forall fun _ hn => ((exp_pos _).ne' hn).elim)).mpr ?_
  refine hh.congr' ?_
  filter_upwards [exp_budget (l := A.power) (m := A.index) h.grows A.grows,
    hu.eventually (eventually_gt_atTop 0)] with n hn hp
  change exp (-A.level n) = _ at hn
  change A.level n ^ (A.power / 2 + 1) * exp (-(1 - c) * A.level n) =
    A.level n * (priced A.price T A.power A.index n * A.level n ^ (A.power / 2)) /
      exp (-(c * A.level n))
  rw [← hn, Real.rpow_add hp, Real.rpow_one,
    show -(1 - c) * A.level n = -A.level n - -(c * A.level n) by ring, exp_sub]
  ring

theorem transfer_relaxed (B : RiskProfile D K T)
    (ha : A.risk P d =O[atTop] (fun n => A.level n * A.optimum P n)) :
    B.atLevel A.level =O[atTop] B.risk P d :=
  B.cost_le_risk h (A.moderate h.grows) (half_pos one_pos)
    (A.confidence_of_small (ha.trans_isLittleO (A.level_over_miss h (half_lt_self one_pos))))

theorem order_of_allowances (B : RiskProfile D K T)
    (hh : ∀ E : ℕ → ℝ, Tendsto E atTop atTop →
      ∃ d : ∀ n, Y n → ProbDist Bool ℝ,
        A.risk P d =o[atTop] (fun n => E n * A.optimum P n) ∧
        B.risk P d =o[atTop] (fun n => E n * B.optimum P n)) :
    A.level =O[atTop] B.level := by
  refine (B.order_iff h.grows (A.moderate h.grows)).mp
    (IsBigO.trans_isTheta (order_of_all_allowances ?_) (B.own_rate h))
  intro E he
  have hm := smaller_allowance he (A.moderate h.grows).grows
  obtain ⟨d, ha, hb⟩ := hh _ hm
  have hx := allowance_order (.of_forall fun _ => min_le_right _ _) hm
  have hy := allowance_order (.of_forall fun _ => min_le_left _ _) hm
  exact (A.transfer_relaxed h B (ha.isBigO.trans (hx.mul (isBigO_refl _ _)))).trans_isLittleO
    (hb.trans_isBigO (hy.mul (isBigO_refl _ _)))

end RiskProfile

end Rati.SLT.LawFamily
