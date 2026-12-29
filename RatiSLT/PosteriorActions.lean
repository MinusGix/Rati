/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ReportRisk
import Rati.Math.FinExtrema

/-! # Finite actions under a general prior

Given a nonnegative loss table, choose a minimizer of posterior
expected loss after every observation. Integrated optimality holds
for every way of breaking ties, even with impossible observations.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W B Y : Type*} [MeasurableSpace W] [Fintype B] [Nonempty B] [Fintype Y]
    {π : Measure W} [IsProbabilityMeasure π] {L : W → B → ℝ}

structure BoundedLoss (L : W → B → ℝ) : Prop where
  measurable : Measurable L
  nonneg : ∀ w a, 0 ≤ L w a
  bound : ∃ M : ℝ, 0 ≤ M ∧ ∀ w a, L w a ≤ M

omit [Nonempty B] [Fintype B] in
theorem BoundedLoss.report (h : BoundedLoss L) (a : B) :
    BoundedReport (fun w => L w a) := by
  obtain ⟨M, hm, hb⟩ := h.bound
  exact ⟨(measurable_pi_apply a).comp h.measurable, M, hm,
    fun w => (abs_of_nonneg (h.nonneg w a)).trans_le (hb w a)⟩

omit [Fintype B] [Nonempty B] in
theorem BoundedLoss.of_continuous [Finite B] [TopologicalSpace W] [CompactSpace W]
    [OpensMeasurableSpace W] (hl : ∀ a, Continuous (fun w => L w a))
    (hn : ∀ w a, 0 ≤ L w a) : BoundedLoss L := by
  let _ := Fintype.ofFinite B
  have hc : Continuous L := continuous_pi hl
  obtain ⟨M, hm⟩ := isCompact_univ.exists_bound_of_continuousOn hc.continuousOn
  refine ⟨hc.measurable, hn, max M 0, le_max_right _ _, fun w a => ?_⟩
  rw [← abs_of_nonneg (hn w a), ← Real.norm_eq_abs]
  exact (norm_le_pi_norm (L w) a).trans ((hm w (mem_univ _)).trans (le_max_left _ _))

variable (P : LawFamily W Y)

def policyRisk (π : Measure W) (L : W → B → ℝ) (d : Y → B) :=
  ∫ w, (P.law w).expect (fun y => L w (d y)) ∂π

def PosteriorOptimal (π : Measure W) (L : W → B → ℝ) (d : Y → B) : Prop :=
  ∀ y a, P.posterior π (fun w => L w (d y)) y ≤ P.posterior π (fun w => L w a) y

def posteriorAction (π : Measure W) (L : W → B → ℝ) (y : Y) : B :=
  (finMin_exists fun a => P.posterior π (fun w => L w a) y).choose

def optimalRisk (π : Measure W) (L : W → B → ℝ) :=
  P.policyRisk π L (P.posteriorAction π L)

omit [IsProbabilityMeasure π] in
theorem posteriorAction_optimal (π : Measure W) (L : W → B → ℝ) :
    P.PosteriorOptimal π L (P.posteriorAction π L) :=
  fun y a => (finMin_exists (fun b => P.posterior π (fun w => L w b) y)).choose_spec.symm.trans_le
    (finMin_le _ a)

omit [Nonempty B] [Fintype B] in
theorem cost_integrable (hl : BoundedLoss L) (a : B) (y : Y) :
    Integrable (fun w => P.law w y * L w a) π := by
  simp_rw [mul_comm (_ : ℝ) (L _ _)]
  exact integrableOn_univ.mp (((hl.report a).moments P y).first)

omit [Nonempty B] [Fintype B] in
theorem actionLoss_integrable (hl : BoundedLoss L) (d : Y → B) :
    Integrable (fun w => (P.law w).expect (fun y => L w (d y))) π :=
  integrable_finsetSum _ fun y _ => P.cost_integrable hl _ y

omit [Nonempty B] [Fintype B] in
theorem policyRisk_eq (hl : BoundedLoss L) (d : Y → B) :
    P.policyRisk π L d =
      (P.average π).expect (fun y => P.posterior π (fun w => L w (d y)) y) := by
  rw [policyRisk]
  simp only [ProbDist.expect]
  rw [integral_finsetSum _ fun y _ => P.cost_integrable hl (d y) y]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [mul_comm (P.average π y)]
  simp_rw [mul_comm (_ : ℝ) (L _ _)]
  simpa only [posterior, PosteriorRisk.report, average_apply, setIntegral_univ]
    using ((hl.report (d y)).moments (π := π) P y).mean_mul.symm

omit [Nonempty B] [Fintype B] [IsProbabilityMeasure π] in
theorem policyRisk_nonneg (hn : ∀ w a, 0 ≤ L w a) (d : Y → B) :
    0 ≤ P.policyRisk π L d :=
  integral_nonneg fun w => Finset.sum_nonneg fun _ _ =>
    mul_nonneg ((P.law w).nonneg _) (hn w _)

theorem optimalRisk_le (hl : BoundedLoss L) (d : Y → B) :
    P.optimalRisk π L ≤ P.policyRisk π L d := by
  rw [optimalRisk, P.policyRisk_eq hl, P.policyRisk_eq hl]
  exact ProbDist.expect_mono _ fun y => P.posteriorAction_optimal π L y (d y)

variable {P}

theorem PosteriorOptimal.risk_eq {d : Y → B} (h : P.PosteriorOptimal π L d)
    (hl : BoundedLoss L) : P.policyRisk π L d = P.optimalRisk π L := by
  refine le_antisymm ?_ (P.optimalRisk_le hl d)
  rw [optimalRisk, P.policyRisk_eq hl, P.policyRisk_eq hl]
  exact ProbDist.expect_mono _ fun y => h y _

end Rati.SLT.LawFamily
