/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.MovingAtom

/-! # A common order at and above the square-root price

When the switch is within one resolution of zero, all positive
coefficients of squared distance give the same order. This holds
even for a different prior at every horizon.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments TwoReports Polynomial
open scoped Topology
open Asymptotics Panels Rati.Math Real

variable {S : Schedule} {C : ℕ → ℝ} {a b u κ : ℝ}

theorem fast_switch_bounds (hp : 0 ≤ a) (hm : b ∈ Icc (0 : ℝ) 1)
    (hu : 0 ≤ u) (hk : 0 ≤ κ) :
    Switch.envelope a b u κ ≤ Switch.envelope a b u 0 ∧
    Switch.envelope a b u 0 ≤ (1 + κ) * Switch.envelope a b u κ := by
  unfold Switch.envelope Switch.excess
  rw [min_eq_left hm.2, zero_mul, sub_zero, max_eq_right hu]
  constructor
  · exact add_le_add le_rfl (min_le_min_left _ (max_le hu
      (sub_le_self _ (mul_nonneg hk hm.1))))
  rcases le_total a (max 0 (u - κ * b)) with h|h
  · rw [min_eq_left h]
    exact (add_le_add le_rfl (min_le_left _ _)).trans
      (le_mul_of_one_le_left (add_nonneg hm.1 hp) (le_add_of_nonneg_right hk))
  rw [min_eq_right h]
  linarith only [min_le_right a u, le_max_right 0 (u - κ * b),
    mul_nonneg hk (le_max_left 0 (u - κ * b))]

theorem fast_switch_rate (hi : BoundedInfo S) (P : ℕ → unitInterval)
    (hc : ∀ᶠ n in atTop, 2 ≤ C n)
    (h : ∀ᶠ n in atTop, 0 < S.exposure n ∧ S.exposure n ≤ (1 + C n) ^ 2) :
    (fun n => switchRisk S (P n) n (C n)) =Θ[atTop]
      fun n => switchEnvelope (P n) (S.exposure n) (C n) 0 := by
  obtain ⟨b, hb, d, hd, hl⟩ := moving_atom_lower hi
  obtain ⟨k, hk, e, he', hu⟩ := moving_atom_upper hi
  have hh : ∀ᶠ n in atTop,
      switchRisk S (P n) n (C n) ≤ e * switchEnvelope (P n) (S.exposure n) (C n) 0 ∧
      switchEnvelope (P n) (S.exposure n) (C n) 0 ≤
        ((1 + b) / d) * switchRisk S (P n) n (C n) := by
    filter_upwards [h, hc] with n hn hd'
    have hc' := zero_le_two.trans hd'
    have hm : switchDistance (S.exposure n) (C n) ∈ Icc (0 : ℝ) 1 := by
      refine ⟨mul_nonneg hn.1.le (sq_nonneg _), ?_⟩
      rw [switchDistance, switchPoint, inv_pow, ← div_eq_mul_inv]
      exact (div_le_one (by positivity)).mpr hn.2
    have hU := switchLog_nonneg (P n) hn.1.le hc'
    have hS := switchUnit_nonneg (P n) hn.1.le hc'
    constructor
    · refine (hu n hn.1 _ _ hd').trans ?_
      have he : 0 ≤ e := he'.le
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (fast_switch_bounds hn.1.le hm hU hk.le).1 hS) he
    refine le_trans (mul_le_mul_of_nonneg_left (fast_switch_bounds hn.1.le hm hU hb.le).2 hS)
      (le_trans ?_ (mul_le_mul_of_nonneg_left (hl n hn.1 (P n) _ hd')
        (by positivity : 0 ≤ (1 + b) / d)))
    unfold switchEnvelope
    exact le_of_eq (by field_simp)
  have hn : ∀ᶠ n in atTop, 0 ≤ switchRisk S (P n) n (C n) ∧
      0 ≤ switchEnvelope (P n) (S.exposure n) (C n) 0 := by
    filter_upwards [h, hc] with n hm hp
    exact ⟨(S.pooledFamily n).optimalRisk_nonneg (prediction.bounded _) _,
      mul_nonneg (switchUnit_nonneg _ hm.1.le (zero_le_two.trans hp))
        (Switch.envelope_nonneg hm.1.le (mul_nonneg hm.1.le (sq_nonneg _)) _ _)⟩
  constructor
  · refine IsBigO.of_bound e ?_
    filter_upwards [hn, hh] with n hp he
    rw [Real.norm_of_nonneg hp.1, Real.norm_of_nonneg hp.2]
    exact he.1
  refine IsBigO.of_bound ((1 + b) / d) ?_
  filter_upwards [hn, hh] with n hp he
  rw [Real.norm_of_nonneg hp.1, Real.norm_of_nonneg hp.2]
  exact he.2

end Rati.SLT.DiscountProbe.FreshPanel.SignPrediction
