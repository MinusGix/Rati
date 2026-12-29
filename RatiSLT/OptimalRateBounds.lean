/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OptimalConfidence
import RatiSLT.ConfidenceInflation

/-! # The subcritical Bayes risk up to a boundary term

If the priced volume s tends to zero, ask for a miss rate
of s for the upper bound, and compare to sqrt(s) for the
lower bound. Both inflate the volume by the same logarithmic
order. The residual is an explicit one-sided prior cost.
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
namespace PricedChoice
variable [TopologicalSpace W] [OpensMeasurableSpace W] [CompactSpace W]
    [MeasurableSingletonClass W] (D : PricedChoice W)
    {C : ℕ → ℝ} {r L s : ℝ}
open Real (rpow_nonneg rpow_pos_of_pos zero_rpow div_rpow exp_le_one_iff)
open Asymptotics ConfidenceRadius
variable {π : Measure W} [IsProbabilityMeasure π] {l m : ℝ} {T : ℕ → ℝ}
    (ht : Tendsto T atTop atTop) (hc : Tendsto C atTop atTop) (hl : 0 < l)
    (hs : Tendsto (priced C T l m) atTop (𝓝 0))
    (hv : HasLLCExponentsOn (weightedPrior π D.costly) univ K l m)
    (he : ∀ c > (0 : ℝ), ConfidenceScale P D.endpoint K
      (fun n => c * budget C T l m n) (resolution T (budget C T l m) c))
include ht hc hl hs hv he

theorem optimal_rate_upper :
    ∃ b > (0 : ℝ), ∀ᶠ n in atTop,
      (P n).optimalRisk π (D.regret (C n)) ≤ b * rate C T l m n + D.blindTail π (C n) := by
  obtain ⟨b, hb, hh⟩ := D.optimal_confidence_upper (he 1 one_pos) hv hc
  have h := priced_volume ht hc hs hl one_pos
  rw [Real.one_rpow] at h
  let A := π.real {D.endpoint} * D.safe D.endpoint
  have hA : 0 ≤ A := mul_nonneg measureReal_nonneg D.safe_pos.le
  refine ⟨A + 2 * b, by positivity, ?_⟩
  filter_upwards [hh, h.eventually (gt_mem_nhds one_lt_two),
    exp_budget (l := l) (m := m) ht hc, rate_pos ht hc hs,
    (budget_grows ht hc hs).eventually (eventually_ge_atTop 1),
    ht.eventually laplaceScale_eventually_pos, hc.eventually (eventually_gt_atTop 0)]
      with n hn h₁ h₂ h₃ h₄ h₅ h₆
  rw [one_mul, h₂] at hn
  have hp : 0 < priced C T l m n := mul_pos h₆ h₅
  have hr : priced C T l m n ≤ rate C T l m n :=
    le_mul_of_one_le_right hp.le (Real.one_le_rpow h₄ (half_pos hl).le)
  refine hn.trans (add_le_add ?_ le_rfl)
  rw [add_mul, mul_assoc (2 : ℝ), mul_left_comm (2 : ℝ)]
  exact add_le_add (mul_le_mul_of_nonneg_left hr hA)
    (mul_le_mul_of_nonneg_left ((div_lt_iff₀ h₃).mp h₁).le hb.le)

theorem optimal_rate_lower (hp : 0 < π.real {D.endpoint}) :
    ∃ a > (0 : ℝ), ∀ᶠ n in atTop,
      a * rate C T l m n ≤
        (P n).optimalRisk π (D.regret (C n)) + D.blindTail π (C n / 2) := by
  let c : ℝ := 1 / 2
  have ha : 0 < c := half_pos one_pos
  obtain ⟨b, hb, hh⟩ := D.optimal_confidence_lower (he c ha) hv hc
  let k := c ^ (l / 2) / 2
  let A := π.real {D.endpoint} * D.safe D.endpoint
  have hA : 0 < A := mul_pos hp D.safe_pos
  have hk : 0 < k := half_pos (rpow_pos_of_pos ha _)
  have h := priced_volume ht hc hs hl ha
  refine ⟨min A (b * k), by positivity, ?_⟩
  filter_upwards [hh, h.eventually (lt_mem_nhds (half_lt_self (rpow_pos_of_pos ha _))),
    (rate_over_miss ht hc hs (c := c) (half_lt_self one_pos)).eventually
      (gt_mem_nhds zero_lt_one), rate_pos ht hc hs] with n hn h₁ h₂ h₃
  refine le_trans (le_min ?_ ?_) hn
  · exact mul_le_mul (min_le_left _ _) (div_lt_one (exp_pos _) |>.mp h₂).le h₃.le hA.le
  have hh' := (lt_div_iff₀ h₃).mp h₁
  refine (mul_le_mul_of_nonneg_right (min_le_right _ _) h₃.le).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hh'.le hb.le

end PricedChoice

end Rati.SLT.LawFamily
