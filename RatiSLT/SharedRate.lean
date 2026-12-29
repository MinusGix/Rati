/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RateUpper

/-! # One confidence test across a family of priors

The same deterministic rule attains the inflated rate at every
profile whose own confidence level is eventually below U.
For a pair of priors simultaneous rate optimality is possible
exactly when their confidence levels are comparable.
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

variable (h : ModerateTests P D.endpoint K T)
include h

theorem ModerateTests.budget_rule (hu : Moderate T U) {c : ℝ} (hc : 0 < c) :
    ∃ f : ∀ n, Y n → Bool, Confident P D.endpoint (fun n => c * U n)
      (fun n y => ProbDist.dirac (f n y)) ∧
      ∀ (A : RiskProfile D K T) (F : ℕ → ℝ),
        (fun n => exp (-(c * U n))) =O[atTop] F → A.ownRate =O[atTop] F →
        A.atLevel U =O[atTop] F → A.risk P (fun n y => ProbDist.dirac (f n y)) =O[atTop] F := by
  have hs := h.scale hu c hc
  obtain ⟨f, hf, he⟩ := hs.use_upper
  let d (n) (y : Y n) : ProbDist Bool ℝ := ProbDist.dirac (f n y)
  refine ⟨f, hf, fun A F hl ho ha => A.risk_upper hf hl ho (IsBigO.trans ?_ ha)⟩
  let _ := (BoundedReport.of_continuous D.costly_continuous).finite_weight
    (π := (A.prior : Measure W))
  obtain ⟨b, hb, hh⟩ := he _ _ _ A.volume
  refine IsBigO.trans_isTheta (IsBigO.of_bound b ?_) (A.level_cost h.grows hu hc).symm
  filter_upwards [hh, A.grows.eventually (eventually_ge_atTop 0)] with n hn hp
  have hh' : D.weightedUse (P n) (A.prior : Measure W) (d n) ≤
      b * laplaceScale A.power A.index (resolution T U c n) := hn
  rw [Real.norm_of_nonneg (mul_nonneg hp (D.weightedUse_nonneg _ _ _))]
  refine (mul_le_mul_of_nonneg_left hh' hp).trans ?_
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (Real.le_norm_self _) hb.le

theorem ModerateTests.shared_rule (hu : Moderate T U) :
    ∃ f : ∀ n, Y n → Bool, ∀ A : RiskProfile D K T, A.level ≤ᶠ[atTop] U →
      A.risk P (fun n y => ProbDist.dirac (f n y)) =Θ[atTop] A.atLevel U := by
  obtain ⟨f, hf, he⟩ := h.budget_rule hu one_pos
  refine ⟨f, fun A ha => ⟨?_, A.cost_le_risk h hu one_pos hf⟩⟩
  have ho := A.own_le_cost h.grows hu ha
  refine he A _ ?_ ho (isBigO_refl _ _)
  simp only [one_mul]
  exact (A.miss_le_rate h.grows ha).trans ho

theorem RiskProfile.transfer_order (A B : RiskProfile D K T)
    (ha : A.risk P d =O[atTop] A.optimum P) (hb : B.risk P d =O[atTop] B.optimum P) :
    A.level =O[atTop] B.level :=
  (B.order_iff h.grows (A.moderate h.grows)).mp
    (((A.transfer_lower h B ha).trans hb).trans_isTheta (B.own_rate h))

theorem ModerateTests.joint_rate_iff (A B : RiskProfile D K T) :
    (∃ d : ∀ n, Y n → ProbDist Bool ℝ,
        A.risk P d =O[atTop] A.optimum P ∧ B.risk P d =O[atTop] B.optimum P) ↔
      A.level =Θ[atTop] B.level := by
  constructor
  · rintro ⟨d, ha, hb⟩
    exact ⟨A.transfer_order h B ha hb, B.transfer_order h A hb ha⟩
  intro he
  have hu := (A.moderate h.grows).maximum (B.moderate h.grows)
  obtain ⟨f, hf⟩ := h.shared_rule hu
  refine ⟨fun n y => ProbDist.dirac (f n y), ?_, ?_⟩
  · refine (hf A (.of_forall fun n => le_max_left _ _)).trans_isBigO
      (IsBigO.trans_isTheta ((A.order_iff h.grows hu).mpr ?_) (A.own_rate h).symm)
    exact max_order (isBigO_refl _ _) he.2
  refine (hf B (.of_forall fun n => le_max_right _ _)).trans_isBigO
    (IsBigO.trans_isTheta ((B.order_iff h.grows hu).mpr ?_) (B.own_rate h).symm)
  exact max_order he.1 (isBigO_refl _ _)

end Rati.SLT.LawFamily
