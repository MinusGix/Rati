/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WorstPrior
import RatiSLT.PosteriorRegret
import Rati.Learning.ThresholdLoss

/-! # A binary decision with one growing price

The expensive action has zero loss at just one state. This state
can carry an atom of the learner's prior. The other action always
has a bounded loss, independent of the price.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [TopologicalSpace W]

structure PricedChoice (W : Type*) [TopologicalSpace W] where
  endpoint : W
  safe : W → ℝ
  costly : W → ℝ
  safe_continuous : Continuous safe
  costly_continuous : Continuous costly
  safe_nonneg : ∀ w, 0 ≤ safe w
  costly_nonneg : ∀ w, 0 ≤ costly w
  safe_pos : 0 < safe endpoint
  zero_iff : ∀ w, costly w = 0 ↔ w = endpoint

namespace PricedChoice

variable (D : PricedChoice W) {c : ℝ} {C : ℕ → ℝ}

def reward (c : ℝ) (w : W) (b : Bool) :=
  if b then -(c * D.costly w) else -D.safe w

def regret (c : ℝ) := actionRegret (D.reward c)

theorem reward_continuous (c : ℝ) (b : Bool) : Continuous (fun w => D.reward c w b) := by
  cases b
  · exact D.safe_continuous.neg
  exact (continuous_const.mul D.costly_continuous).neg

theorem safe_regret (c : ℝ) (w : W) :
    D.regret c w false = max (D.safe w - c * D.costly w) 0 := by
  simp [regret, binary_regret_eq, payoffGap, reward, sub_eq_add_neg, add_comm]

theorem costly_regret (c : ℝ) (w : W) :
    D.regret c w true = max 0 (c * D.costly w - D.safe w) := by
  simp [regret, binary_regret_eq, payoffGap, reward, sub_eq_add_neg, add_comm]

@[simp] theorem zero : D.costly D.endpoint = 0 := (D.zero_iff _).mpr rfl

@[simp] theorem endpoint_safe (c : ℝ) : D.regret c D.endpoint false = D.safe D.endpoint := by
  simp [D.safe_regret, max_eq_left D.safe_pos.le]

@[simp] theorem endpoint_costly (c : ℝ) : D.regret c D.endpoint true = 0 := by
  simp [D.costly_regret, max_eq_left (neg_nonpos.mpr D.safe_pos.le)]

theorem safe_bound (hc : 0 ≤ c) (w : W) : D.regret c w false ≤ D.safe w := by
  rw [safe_regret]
  exact max_le (sub_le_self _ (mul_nonneg hc (D.costly_nonneg _))) (D.safe_nonneg _)

theorem costly_bound (hc : 0 ≤ c) (w : W) : D.regret c w true ≤ c * D.costly w := by
  rw [costly_regret]
  exact max_le (mul_nonneg hc (D.costly_nonneg _)) (sub_le_self _ (D.safe_nonneg _))

theorem safe_limit (hc : Tendsto C atTop atTop) (w : W) :
    Tendsto (fun n => D.regret (C n) w false) atTop
      (𝓝 (({D.endpoint} : Set W).indicator D.safe w)) := by
  by_cases h : w = D.endpoint
  · subst w
    simp only [endpoint_safe, indicator_of_mem, mem_singleton_iff]
    exact tendsto_const_nhds
  rw [indicator_of_notMem (show w ∉ ({D.endpoint} : Set W) from h)]
  have hp := (D.costly_nonneg w).lt_of_ne (Ne.symm (mt (D.zero_iff w).mp h))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(hc.atTop_mul_const hp).eventually (eventually_ge_atTop (D.safe w))] with n hn
  rw [safe_regret, max_eq_right (sub_nonpos.mpr hn)]

variable [MeasurableSpace W] [OpensMeasurableSpace W] [CompactSpace W]

theorem bounded (c : ℝ) : BoundedLoss (D.regret c) :=
  bounded_regret (D.reward_continuous c)

variable [MeasurableSingletonClass W] (π : Measure W) [IsProbabilityMeasure π]

theorem safe_integral (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => ∫ w, D.regret (C n) w false ∂π) atTop
      (𝓝 (π.real {D.endpoint} * D.safe D.endpoint)) := by
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := π)
    (F := fun n w => D.regret (C n) w false) (f := ({D.endpoint} : Set W).indicator D.safe)
    D.safe (.of_forall fun n => ((D.bounded _).report false).measurable.aestronglyMeasurable)
    (by
      filter_upwards [hc.eventually (eventually_ge_atTop 0)] with n hn
      exact .of_forall fun w => (Real.norm_of_nonneg ((D.bounded _).nonneg w false)).trans_le
        (D.safe_bound hn w))
    (D.safe_continuous.integrable_of_hasCompactSupport (.of_compactSpace _))
    (.of_forall (D.safe_limit hc))
  rwa [integral_indicator (measurableSet_singleton _), integral_singleton, smul_eq_mul] at hh

omit [MeasurableSingletonClass W] in
theorem risk_le_safe {Y : Type*} [Fintype Y] (P : LawFamily W Y) (c : ℝ) :
    P.optimalRisk π (D.regret c) ≤ ∫ w, D.regret c w false ∂π := by
  simpa only [policyRisk, ProbDist.expect_const] using
    (P.optimalRisk_le (π := π) (D.bounded c) (fun _ => false))

variable {Y : ℕ → Type*} [∀ n, Fintype (Y n)] (P : ∀ n, LawFamily W (Y n))

/-- No experiment is needed for priors that give the endpoint zero mass. -/
theorem of_no_atom (hc : Tendsto C atTop atTop) (h : π {D.endpoint} = 0) :
    Tendsto (fun n => (P n).optimalRisk π (D.regret (C n))) atTop (𝓝 0) := by
  have ht := D.safe_integral π hc
  rw [Measure.real, h, ENNReal.toReal_zero, zero_mul] at ht
  exact squeeze_zero (fun n => (P n).optimalRisk_nonneg (D.bounded _) π)
    (fun n => D.risk_le_safe π (P n) _) ht

end PricedChoice

end Rati.SLT.LawFamily
