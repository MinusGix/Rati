/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RiskProfile

/-! # A fast rate at one prior forces costs at another

An atom turns a small integrated regret into a pointwise miss
guarantee. Every other prior must then pay for alternatives that
the experiment cannot exclude at that level of confidence.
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

theorem confidence_of_small
    (ho : A.risk P d =o[atTop] (fun n => exp (-U n))) :
    Confident P D.endpoint U d := by
  have hp := mul_pos A.atom D.safe_pos
  filter_upwards [ho.def hp] with n hn
  unfold risk at hn
  rw [Real.norm_of_nonneg (D.ruleRisk_nonneg _ _ _ _), Real.norm_of_nonneg (exp_pos _).le] at hn
  exact (mul_le_mul_iff_right₀ hp).mp ((D.missedEndpoint_le _ _ _ _).trans hn)

theorem forces_confidence (h : ModerateTests P D.endpoint K T)
    (ho : A.risk P d =O[atTop] A.optimum P) {c : ℝ} (hc : c < 1) :
    Confident P D.endpoint (fun n => c * A.level n) d := by
  refine A.confidence_of_small ((ho.trans_isTheta (A.own_rate h)).trans_isLittleO ?_)
  refine (isLittleO_iff_tendsto' (.of_forall fun _ hn => ((exp_pos _).ne' hn).elim)).mpr ?_
  exact rate_over_miss h.grows A.grows A.learns hc

theorem cost_le_risk (h : ModerateTests P D.endpoint K T)
    (hu : Moderate T U) {c : ℝ} (hc : 0 < c)
    (hd : Confident P D.endpoint (fun n => c * U n) d) :
    A.atLevel U =O[atTop] A.risk P d := by
  have hs := h.scale hu c hc
  obtain ⟨b, hb, hh⟩ := D.confidence_lower hs A.volume A.grows
  have ht := A.boundary.isBigO.trans (A.own_le h d)
  refine (A.level_cost h.grows hu hc).trans_isBigO ?_
  refine IsBigO.trans ?_ ((isBigO_refl _ _).add ht)
  refine IsBigO.of_bound b⁻¹ ?_
  filter_upwards [hh, hd, A.grows.eventually (eventually_ge_atTop 0),
    hs.precision.eventually (laplaceScale_eventually_pos (lam := A.power) (theta := A.index))]
    with n hn he hp hv
  rw [priced, Real.norm_of_nonneg (mul_nonneg hp hv.le), ← div_eq_inv_mul, le_div_iff₀' hb]
  exact (hn (d n) he).trans (Real.le_norm_self _)

theorem transfer_lower (h : ModerateTests P D.endpoint K T)
    (B : RiskProfile D K T) (ho : A.risk P d =O[atTop] A.optimum P) :
    B.atLevel A.level =O[atTop] B.risk P d :=
  B.cost_le_risk h (A.moderate h.grows) (half_pos one_pos)
    (A.forces_confidence h ho (half_lt_self one_pos))

end RiskProfile

end Rati.SLT.LawFamily
