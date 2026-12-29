/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EndpointAdvantage

/-! # Recovering Bayes regret from data sampled at the endpoint

Average the clipped posterior cost of the expensive action under
the endpoint data law. A bound independent of the experiment
compares this number times the prior atom with integrated regret.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W Y : Type*} [MeasurableSpace W] [Fintype Y]
    {π : Measure W} [IsProbabilityMeasure π] {g : W → ℝ}
    (P : LawFamily W Y)

namespace PricedChoice
variable [TopologicalSpace W] (D : PricedChoice W) {M c r : ℝ}

def clipped (π : Measure W) (c : ℝ) (y : Y) :=
  min (D.safe D.endpoint) (c * P.posterior π D.costly y)

def endpointRisk (π : Measure W) (c : ℝ) :=
  (P.law D.endpoint).expect (D.clipped P π c)

theorem clipped_nonneg (π : Measure W) (hc : 0 ≤ c) (y : Y) : 0 ≤ D.clipped P π c y :=
  le_min D.safe_pos.le (mul_nonneg hc (P.posterior_nonnegative π D.costly_nonneg y))

theorem clipped_le (π : Measure W) (c : ℝ) (y : Y) :
    D.clipped P π c y ≤ D.safe D.endpoint := min_le_left _ _

theorem endpoint_gain (π : Measure W) (c : ℝ) :
    ∑ y, π.real {D.endpoint} * P.law D.endpoint y *
      max (D.safe D.endpoint - c * P.posterior π D.costly y) 0 =
      π.real {D.endpoint} * (D.safe D.endpoint - D.endpointRisk P π c) := by
  unfold endpointRisk
  conv => rhs; rhs; lhs; rw [← (P.law D.endpoint).expect_const (D.safe D.endpoint)]
  simp only [ProbDist.expect, ← Finset.sum_sub_distrib, Finset.mul_sum]
  refine Finset.sum_congr rfl fun y _ => ?_
  have he (a b : ℝ) : a - min a b = max (a - b) 0 := by
    rcases le_total a b with h | h
    · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
    rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]
  rw [mul_assoc, ← mul_sub, clipped, he]

variable [OpensMeasurableSpace W] [CompactSpace W] [MeasurableSingletonClass W]

theorem total_advantage_error (hM : 0 < M) (hu : ∀ w, D.safe w ≤ M)
    (hc : 0 ≤ c) (hr : 0 < r) :
    |(∑ y, D.advantage P c π y) -
      π.real {D.endpoint} * (D.safe D.endpoint - D.endpointRisk P π c)| ≤
    (∫ w, (D.ceiling hM).regret (c / r) w false ∂π) -
      π.real {D.endpoint} * M + M / r := by
  rw [← D.endpoint_gain, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun y _ =>
    D.advantage_error P hM hu hc hr y).trans_eq ?_)
  rw [Finset.sum_add_distrib, Finset.sum_sub_distrib,
    P.sum_predictiveMoment (((D.ceiling hM).bounded _).report _),
    ← Finset.sum_mul, ← Finset.mul_sum, ProbDist.sum_eq_one, mul_one,
    ← Finset.sum_mul, ProbDist.sum_eq_one, one_mul]

theorem endpoint_error (hM : 0 < M) (hu : ∀ w, D.safe w ≤ M)
    (hc : 0 ≤ c) (hr : 0 < r) :
    |P.optimalRisk π (D.regret c) - π.real {D.endpoint} * D.endpointRisk P π c| ≤
      |(∫ w, D.regret c w false ∂π) - π.real {D.endpoint} * D.safe D.endpoint| +
        ((∫ w, (D.ceiling hM).regret (c / r) w false ∂π) -
          π.real {D.endpoint} * M + M / r) := by
  have hh := D.total_advantage_error P (π := π) hM hu hc hr
  have he := D.risk_advantage P (π := π) c
  rw [abs_le] at hh ⊢
  constructor <;> linarith only [he, hh.1, hh.2,
    le_abs_self ((∫ w, D.regret c w false ∂π) - π.real {D.endpoint} * D.safe D.endpoint),
    neg_le_abs ((∫ w, D.regret c w false ∂π) - π.real {D.endpoint} * D.safe D.endpoint)]

end PricedChoice

end Rati.SLT.LawFamily
