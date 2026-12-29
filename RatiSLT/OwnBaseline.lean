/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CostlyPosterior

/-! # The same learner with no observations

A nontrivial prior with positive mass on the endpoint has a
positive limiting no-data regret. Its risk ratio has limits
given by the clipped posterior under the endpoint law.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

namespace PricedChoice

variable {W : Type*} [MeasurableSpace W] [TopologicalSpace W] [OpensMeasurableSpace W]
    [CompactSpace W] [MeasurableSingletonClass W] (D : PricedChoice W)
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] (P : ∀ n, LawFamily W (Y n))
    (π : Measure W) [IsProbabilityMeasure π] {C : ℕ → ℝ}

omit [MeasurableSingletonClass W] in
/-- The safe policy becomes optimal under every uninformative law
once even the prior expected cost favors the safe action. -/
theorem blind_eq_safe {A : Type*} [Fintype A] (Q : LawFamily W A) (c : ℝ)
    (he : ∀ w, Q.law w = Q.law D.endpoint)
    (h : (∫ w, D.safe w ∂π) ≤ c * ∫ w, D.costly w ∂π) :
    Q.optimalRisk π (D.regret c) = ∫ w, D.regret c w false ∂π := by
  have hh (f : W → ℝ) (y : A) : Q.predictiveMoment π f y =
      (∫ w, f w ∂π) * Q.law D.endpoint y := by
    rw [predictiveMoment, ← integral_mul_const]
    apply integral_congr_ae
    filter_upwards with w
    rw [he w]
  have hz (y : A) : D.advantage Q c π y = 0 := by
    rw [advantage, mul_left_comm (Q.average π y) c,
      ← Q.predictiveMoment_eq (.of_continuous D.costly_continuous), hh, hh, ← mul_assoc]
    exact max_eq_right (sub_nonpos.mpr (mul_le_mul_of_nonneg_right h
      ((Q.law D.endpoint).nonneg _)))
  simpa only [hz, Finset.sum_const_zero, add_zero] using D.risk_advantage Q (π := π) c

theorem costly_mean_pos (h : π.real {D.endpoint} < 1) : 0 < ∫ w, D.costly w ∂π := by
  rw [integral_pos_iff_support_of_nonneg D.costly_nonneg
    (D.costly_continuous.integrable_of_hasCompactSupport (.of_compactSpace _))]
  have he : Function.support D.costly = ({D.endpoint} : Set W)ᶜ := by
    ext w
    simp [Function.mem_support, D.zero_iff]
  rw [he]
  have hp : 0 < π.real {D.endpoint}ᶜ := by
    rw [probReal_compl_eq_one_sub (measurableSet_singleton _)]
    exact sub_pos.mpr h
  exact ENNReal.toReal_pos_iff.mp hp |>.1

theorem blind_limit {A : Type*} [Fintype A] (Q : LawFamily W A)
    (he : ∀ w, Q.law w = Q.law D.endpoint)
    (hc : Tendsto C atTop atTop) (h : π.real {D.endpoint} < 1) :
    Tendsto (fun n => Q.optimalRisk π (D.regret (C n))) atTop
      (𝓝 (π.real {D.endpoint} * D.safe D.endpoint)) := by
  refine (D.safe_integral π hc).congr' ?_
  filter_upwards [(hc.atTop_mul_const (D.costly_mean_pos π h)).eventually
    (eventually_ge_atTop (∫ w, D.safe w ∂π))] with n hn
  exact (D.blind_eq_safe π Q _ he hn).symm

theorem own_limit_iff {A : Type*} [Fintype A] (Q : LawFamily W A)
    (he : ∀ w, Q.law w = Q.law D.endpoint)
    (hc : Tendsto C atTop atTop) (h : π.real {D.endpoint} ∈ Ioo (0 : ℝ) 1) (b : ℝ) :
    Tendsto (fun n => (P n).optimalRisk π (D.regret (C n)) / Q.optimalRisk π (D.regret (C n)))
      atTop (𝓝 b) ↔ Tendsto (fun n => D.endpointRisk (P n) π (C n)) atTop
        (𝓝 (D.safe D.endpoint * b)) := by
  rw [← D.scaled_limit_iff P π hc h.1]
  have hp := mul_pos h.1 D.safe_pos
  have ht := D.blind_limit π Q he hc h.2
  constructor
  · intro hh
    rw [← mul_assoc, mul_comm _ b]
    refine (hh.mul ht).congr' ?_
    filter_upwards [ht.eventually (lt_mem_nhds hp)] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  intro hh
  rw [← mul_assoc] at hh
  have hv := hh.div ht hp.ne'
  rw [mul_div_cancel_left₀ _ hp.ne'] at hv
  exact hv

end PricedChoice

end Rati.SLT.LawFamily
