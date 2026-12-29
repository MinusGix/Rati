/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionDual
import RatiSLT.PosteriorMeasure

/-! # Randomized rules supported on two Bayes rules

Drawing one of the two rules independently of the record
is equivalent in risk to mixing their actions at every record.
An integrated minimizer chooses a posterior minimizer at
each observation.
-/

noncomputable section
namespace Rati.SLT.DecisionInterval
open Rati.Learning MeasureTheory Set Filter LawFamily
open scoped Topology
variable {W Y B : Type*} [MeasurableSpace W] [Fintype Y] [Fintype B]
    {L : W → B → ℝ} {p q : unitInterval}
    (F : LawFamily W Y) (μ ν : ProbabilityMeasure W)

def deterministic [DecidableEq B] (i : Y → B) (y : Y) : ProbDist B ℝ := ProbDist.dirac (i y)

def lottery [DecidableEq B] (t : unitInterval) (i j : Y → B) (y : Y) : ProbDist B ℝ :=
  ProbDist.mix t.val t.property.1 t.property.2 (deterministic i y) (deterministic j y)

theorem deterministic_risk [DecidableEq B] (L : W → B → ℝ) (i : Y → B) :
    F.policyRisk (μ : Measure W) (mixedLoss L) (deterministic i) =
      F.policyRisk (μ : Measure W) L i := by
  simp only [policyRisk, mixedLoss, deterministic, ProbDist.expect_dirac]

theorem lottery_risk [DecidableEq B] (hl : BoundedLoss L) (t : unitInterval) (i j : Y → B) :
    F.policyRisk (μ : Measure W) (mixedLoss L) (lottery t i j) =
      blend t (F.policyRisk (μ : Measure W) L i) (F.policyRisk (μ : Measure W) L j) := by
  rw [F.policyRisk_eq hl.mixed, F.policyRisk_eq hl, F.policyRisk_eq hl]
  simp only [lottery, F.posterior_mixed hl, ProbDist.expect_mix, deterministic,
    ProbDist.expect_dirac, ProbDist.expect_add, ProbDist.expect_const_mul, blend]

theorem bayes_iff [Nonempty B] (hl : BoundedLoss L) (i : Y → B) :
    F.policyRisk (μ : Measure W) L i = F.optimalRisk (μ : Measure W) L ↔
      F.PosteriorOptimal (μ : Measure W) L i := by
  refine ⟨?_, fun h => h.risk_eq hl⟩
  intro he y a
  let m := (μ : Measure W)
  let g := F.posteriorAction m L
  rcases ((F.average m).nonneg y).eq_or_lt with hy|hy
  · rw [← F.posteriorMeasure_integral, ← F.posteriorMeasure_integral,
      F.posteriorMeasure_zero hy.symm]
    simp
  have hu (z : Y) (_ : z ∈ Finset.univ) :
      F.average m z * F.posterior m (fun w => L w (g z)) z ≤
      F.average m z * F.posterior m (fun w => L w (i z)) z :=
    mul_le_mul_of_nonneg_left (F.posteriorAction_optimal m L z (i z)) ((F.average m).nonneg z)
  rw [optimalRisk, F.policyRisk_eq hl, F.policyRisk_eq hl] at he
  have hh := (Finset.sum_eq_sum_iff_of_le hu).mp he.symm y (Finset.mem_univ _)
  exact (mul_left_cancel₀ hy.ne' hh).symm.trans_le (F.posteriorAction_optimal m L y a)

end Rati.SLT.DecisionInterval
