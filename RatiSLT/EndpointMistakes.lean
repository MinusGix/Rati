/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PricedChoice

/-! # Exponential tests for growing stakes

A false alarm costs the safe loss at the endpoint. Away from
the endpoint the cost of a miss grows, but the test offsets it
with an exponential factor in the very same variable.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology

variable {W : Type*} [TopologicalSpace W]
namespace PricedChoice
open Real

variable (D : PricedChoice W) {c K : ℝ} {C : ℕ → ℝ}
    {Y : Type*} [Fintype Y]

def missed (K c : ℝ) (w : W) := c * D.costly w * exp (-(c * D.costly w / (4 * K)))

theorem missed_continuous (K c : ℝ) : Continuous (D.missed K c) := by
  unfold missed
  have := D.costly_continuous
  fun_prop

theorem missed_nonneg (K : ℝ) (hc : 0 ≤ c) (w : W) : 0 ≤ D.missed K c w :=
  mul_nonneg (mul_nonneg hc (D.costly_nonneg w)) (exp_pos _).le

theorem missed_bound (hK : 0 < K) (c : ℝ) (w : W) : D.missed K c w ≤ 4 * K := by
  rw [missed, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
  have hh := add_one_le_exp (c * D.costly w / (4 * K))
  rw [mul_comm (4 * K) (exp _), ← div_le_iff₀ (by positivity)]
  exact (le_add_of_nonneg_right zero_le_one).trans hh

theorem missed_limit (hK : 0 < K) (hc : Tendsto C atTop atTop) (w : W) :
    Tendsto (fun n => D.missed K (C n) w) atTop (𝓝 0) := by
  rcases (D.costly_nonneg w).eq_or_lt with h | h
  · simpa only [missed, ← h, mul_zero, zero_mul] using
      (tendsto_const_nhds (x := (0 : ℝ)) (f := (atTop : Filter ℕ)))
  have ht := ((Real.tendsto_pow_mul_exp_neg_atTop_nhds_zero 1).comp
    ((hc.atTop_mul_const h).atTop_div_const (by positivity : 0 < 4 * K))).const_mul (4 * K)
  simp only [Function.comp_def, pow_one, mul_zero, ← mul_assoc, mul_div_cancel₀ _ (by positivity :
    4 * K ≠ 0)] at ht
  exact ht

variable [MeasurableSpace W] [OpensMeasurableSpace W]
    {P : LawFamily W Y} (ρ : Measure W) [IsProbabilityMeasure ρ]

theorem missed_integral (hK : 0 < K) (hc : Tendsto C atTop atTop) :
    Tendsto (fun n => ∫ w, D.missed K (C n) w ∂ρ) atTop (𝓝 0) := by
  have hh := tendsto_integral_filter_of_dominated_convergence (μ := ρ)
    (F := fun n => D.missed K (C n)) (f := fun _ => 0) (fun _ => 4 * K)
    (.of_forall fun n => (D.missed_continuous _ _).aestronglyMeasurable)
    (by
      filter_upwards [hc.eventually (eventually_ge_atTop 0)] with n hn
      exact .of_forall fun w => (Real.norm_of_nonneg (D.missed_nonneg K hn w)).trans_le
        (D.missed_bound hK _ w))
    (integrable_const _) (.of_forall (D.missed_limit hK hc))
  rwa [integral_zero] at hh

variable [CompactSpace W] {f : Y → ℝ}

def test (f : Y → ℝ) (t : ℝ) (y : Y) := decide (f y ≤ t)

omit [OpensMeasurableSpace W] [CompactSpace W] in
theorem false_alarm (hf : (P.law D.endpoint).expect (fun y => exp (f y)) ≤ 1) (t c : ℝ) :
    (P.law D.endpoint).expect (fun y => D.regret c D.endpoint (test f t y)) ≤
      D.safe D.endpoint * exp (-t) := by
  have hs := D.safe_pos
  let a := D.safe D.endpoint * exp (-t)
  have ha : 0 ≤ a := by unfold a; positivity
  apply le_trans _ ((mul_le_mul_of_nonneg_left hf ha).trans_eq (mul_one _))
  rw [← ProbDist.expect_const_mul]
  apply ProbDist.expect_mono
  intro y
  by_cases h : f y ≤ t
  · rw [show test f t y = true from decide_eq_true h, D.endpoint_costly]
    exact mul_nonneg ha (exp_pos _).le
  rw [show test f t y = false from decide_eq_false h, D.endpoint_safe]
  unfold a
  rw [mul_assoc, ← exp_add]
  apply le_mul_of_one_le_right hs.le
  exact one_le_exp_iff.mpr (by linarith)

theorem missed_cost (hc : 0 ≤ c)
    (hf : ∀ w, (P.law w).expect (fun y => exp (-f y)) ≤
      exp ((1 - c * D.costly w / K) / 4)) (t : ℝ) (w : W) :
    (P.law w).expect (fun y => D.regret c w (test f t y)) ≤
      D.regret c w false + exp (t + 1 / 4) * D.missed K c w := by
  have hp := mul_nonneg hc (D.costly_nonneg w)
  have hn := (D.bounded c).nonneg w false
  have he : exp (t + 1 / 4) * D.missed K c w =
      c * D.costly w * exp t * exp ((1 - c * D.costly w / K) / 4) := by
    rw [missed, mul_left_comm, ← mul_assoc, mul_assoc (c * _), mul_assoc (c * _),
      ← exp_add, ← exp_add]
    congr 2
    ring
  rw [he]
  apply le_trans _ (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left (hf w) (mul_nonneg hp (exp_pos t).le)))
  rw [← ProbDist.expect_const_mul, ← (P.law w).expect_const (D.regret c w false),
    ← ProbDist.expect_add]
  apply ProbDist.expect_mono
  intro y
  by_cases h : f y ≤ t
  · rw [show test f t y = true from decide_eq_true h, mul_assoc, ← exp_add]
    refine (D.costly_bound hc w).trans ((le_mul_of_one_le_right hp ?_).trans
      (le_add_of_nonneg_left hn))
    exact one_le_exp_iff.mpr (by linarith)
  rw [show test f t y = false from decide_eq_false h]
  exact le_add_of_nonneg_right (by positivity)

end PricedChoice

end Rati.SLT.LawFamily
