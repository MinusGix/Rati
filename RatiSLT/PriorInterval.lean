/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionLottery

/-! # A minimax decision on a segment of priors

The state space may be any measurable space. Only actions
and observations are finite. Both policies used in the
lottery minimize expected posterior loss given every record
for a common intermediate prior.
-/

noncomputable section
namespace Rati.SLT.DecisionInterval
open Rati.Learning MeasureTheory Set Filter LawFamily
open scoped Topology
variable {W Y B : Type*} [MeasurableSpace W] [Fintype Y] [Fintype B]
    {L : W → B → ℝ} {p q : unitInterval}
    (F : LawFamily W Y) (μ ν : ProbabilityMeasure W)

def priorAt (t : unitInterval) : ProbabilityMeasure W :=
  populationMix ν μ t.property.1 (sub_nonneg.mpr t.property.2) (add_sub_cancel _ _)

omit [Fintype B] in
theorem priorAt_risk (hl : BoundedLoss L) (d : Y → B) (t : unitInterval) :
    F.policyRisk (priorAt μ ν t : Measure W) L d =
      blend t (F.policyRisk (μ : Measure W) L d) (F.policyRisk (ν : Measure W) L d) :=
  (populationMean_mix ν μ t.property.1 (sub_nonneg.mpr t.property.2) (add_sub_cancel _ _)
    (F.actionLoss_integrable hl d) (F.actionLoss_integrable hl d)).trans (add_comm _ _)

variable [DecidableEq B] [Nonempty B] (hl : BoundedLoss L)

def priorProblem : Problem (Y → B) (Y → ProbDist B ℝ) where
  pure := deterministic
  draw := lottery
  risk d t := F.policyRisk (priorAt μ ν t : Measure W) (mixedLoss L) d
  best t := F.optimalRisk (priorAt μ ν t : Measure W) L
  lower d _ := F.optimalRisk_le_mixed hl d
  attained t := ⟨F.posteriorAction (priorAt μ ν t : Measure W) L,
    deterministic_risk F _ _ _⟩
  affine d t := by
    rw [priorAt_risk _ _ _ hl.mixed d t, priorAt_risk _ _ _ hl.mixed d 0,
      priorAt_risk _ _ _ hl.mixed d 1]
    simp only [blend, show (0 : unitInterval).val = 0 from rfl,
      show (1 : unitInterval).val = 1 from rfl, sub_zero, one_mul, zero_mul, add_zero,
      sub_self, zero_add]
  lottery t i j x := by
    rw [lottery_risk F _ hl, deterministic_risk, deterministic_risk]

theorem prior_minimax (hpq : p ≤ q)
    (hp : 0 < F.optimalRisk (priorAt μ ν p : Measure W) L)
    (hq : 0 < F.optimalRisk (priorAt μ ν q : Measure W) L) :
    let A := priorProblem F μ ν hl
    ∃ x ∈ Icc p q, ∃ (i j : Y → B) (t : unitInterval),
      F.PosteriorOptimal (priorAt μ ν x : Measure W) L i ∧
      F.PosteriorOptimal (priorAt μ ν x : Measure W) L j ∧
      A.ratio (lottery t i j) p = A.value p q ∧ A.ratio (lottery t i j) q = A.value p q ∧
      IsGreatest (A.ratio (lottery t i j) '' Icc p q) (A.value p q) ∧
      IsLeast (range fun d => A.worst d p q) (A.value p q) ∧
      IsGreatest (range (A.chordRatio p q)) (A.value p q) := by
  classical
  intro A
  obtain ⟨x, hx, i, j, t, hi, hj, _, ha, hb, hu, hv⟩ := A.minimax hpq hp hq
  have he (d : Y → B) (hd : A.risk (A.pure d) x = A.best x) :
      F.PosteriorOptimal (priorAt μ ν x : Measure W) L d :=
    (bayes_iff F _ hl d).mp ((deterministic_risk F _ L d).symm.trans hd)
  exact ⟨x, hx, i, j, t, he i hi, he j hj, ha, hb, hu, hv, A.dual hpq hp hq⟩

end Rati.SLT.DecisionInterval
