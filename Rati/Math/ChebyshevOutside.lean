/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.Extremal
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.LinearAlgebra.Lagrange
import Mathlib.Tactic.Positivity

/-! # Extrapolating a real polynomial from an interval -/

public section
noncomputable section
namespace Rati.Math.Extrapolation
open Polynomial Polynomial.Chebyshev Set Real

variable {n : ℕ} {P : ℝ[X]} {x r : ℝ}

private def weight (n : ℕ) (x : ℝ) (i : ℕ) :=
  (∏ j ∈ (Finset.range (n + 1)).erase i, (node n i - node n j))⁻¹ *
  (∏ j ∈ (Finset.range (n + 1)).erase i, (x - node n j))

private theorem eval_nodes (hd : P.degree ≤ n) (x : ℝ) :
    sumNodes n (weight n x) P = P.eval x := by
  have ha : P.degree < (Finset.range (n + 1)).card := by
    rw [Finset.card_range]
    exact hd.trans_lt (by norm_cast; simp)
  unfold sumNodes weight
  nth_rw 2 [Lagrange.eq_interpolate (strictAntiOn_node n).injOn ha]
  rw [Lagrange.interpolate_eq_sum, eval_finsetSum, ← Nat.range_succ_eq_Iic]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [eval_prod, div_eq_mul_inv, mul_assoc]

theorem extremal (hd : P.degree ≤ n) (hx : 1 ≤ x)
    (hp : ∀ t ∈ Icc (-1 : ℝ) 1, |P.eval t| ≤ 1) :
    P.eval x ≤ (T ℝ n).eval x := by
  have h (i : ℕ) (hi : i ≤ n) : 0 ≤ (-1) ^ i * weight n x i := by
    rw [weight, ← mul_assoc]
    have ht := (inv_pos_of_pos (zero_lt_prod_node_sub_node hi)).le
    rw [mul_inv, ← inv_pow, inv_neg_one] at ht
    exact mul_nonneg ht (Finset.prod_nonneg fun _ _ =>
      sub_nonneg.mpr (node_mem_Icc.2.trans hx))
  rw [← eval_nodes hd, ← eval_nodes (show (T ℝ n).degree ≤ n by simp)]
  exact sumNodes_le_sumNodes_T h hp

/-- A degree n polynomial bounded by r on [-1,1] can grow by at
most the value of the n-th Chebyshev polynomial at x ≥ 1. -/
theorem bound (hd : P.degree ≤ n) (hx : 1 ≤ x) (hr : 0 < r)
    (hp : ∀ t ∈ Icc (-1 : ℝ) 1, |P.eval t| ≤ r) :
    P.eval x ≤ r * (T ℝ n).eval x := by
  have ha : (C r⁻¹ * P).degree ≤ n := by
    rw [degree_C_mul (inv_ne_zero hr.ne')]
    exact hd
  have hb (t) (ht : t ∈ Icc (-1 : ℝ) 1) : |(C r⁻¹ * P).eval t| ≤ 1 := by
    rw [eval_mul, eval_C, abs_mul, abs_inv, abs_of_pos hr, inv_mul_le_iff₀ hr, mul_one]
    exact hp t ht
  have hu := extremal ha hx hb
  rwa [eval_mul, eval_C, inv_mul_le_iff₀ hr] at hu

theorem geometric (hd : P.degree ≤ n) {s : ℝ} (hs : 1 ≤ s) (hr : 0 < r)
    (hp : ∀ t ∈ Icc (-1 : ℝ) 1, |P.eval t| ≤ r) :
    P.eval ((s + s⁻¹) / 2) ≤ r * s ^ n := by
  have hpos : 0 < s := zero_lt_one.trans_le hs
  have hx : 1 ≤ (s + s⁻¹) / 2 := by
    field_simp
    nlinarith [sq_nonneg (s - 1)]
  refine (bound hd hx hr hp).trans (mul_le_mul_of_nonneg_left ?_ hr.le)
  rw [← cosh_log hpos, T_real_cosh, Int.cast_natCast, cosh_eq]
  have hn : 0 ≤ (n : ℝ) * log s := mul_nonneg (by positivity) (log_nonneg hs)
  have h := exp_le_exp.mpr (neg_le_self hn)
  rw [exp_nat_mul, exp_log hpos] at h ⊢
  linarith

/-- The observed interval may be open and have either orientation. -/
theorem affine (hd : P.natDegree ≤ n) {s c d : ℝ} (hs : 1 ≤ s)
    (hp : ∀ t ∈ Ioo (-1 : ℝ) 1, |P.eval (c + d * t)| ≤ r) :
    P.eval (c + d * ((s + s⁻¹) / 2)) ≤ r * s ^ n := by
  let Q := P.comp (C c + X * C d)
  have he (t : ℝ) : Q.eval t = P.eval (c + d * t) := by
    unfold Q
    rw [eval_comp, eval_add, eval_C, eval_mul, eval_X, eval_C, mul_comm t]
  rw [← he]
  have hq (t : ℝ) (ht : t ∈ Ioo (-1 : ℝ) 1) : |Q.eval t| ≤ r := he t ▸ hp t ht
  rcases lt_or_ge 0 r with hr|hr
  · have hc : IsClosed {x | |Q.eval x| ≤ r} := isClosed_le Q.continuous.abs continuous_const
    have hcl : Icc (-1 : ℝ) 1 ⊆ {x | |Q.eval x| ≤ r} := by
      rw [← closure_Ioo (by norm_num : (-1:ℝ) ≠ 1)]
      exact closure_minimal (fun t ht => hq t ht) hc
    refine geometric ?_ hs hr (fun t ht => hcl ht)
    have hl : (C c + X * C d).natDegree ≤ 1 :=
      (natDegree_add_le_of_le (show (C c).natDegree ≤ 1 by simp)
        (natDegree_mul_C_le X d)).trans (by simp)
    have hn : Q.natDegree ≤ n :=
      natDegree_comp_le.trans ((Nat.mul_le_mul hd hl).trans (by simp))
    exact degree_le_natDegree.trans (by exact_mod_cast hn)
  have hn := (abs_nonneg _).trans (hq 0 (by constructor <;> norm_num))
  have hzero : Q = 0 := by
    refine eq_of_infinite_eval_eq _ _ ((Ioo_infinite (by norm_num : (-1:ℝ) < 1)).mono ?_)
    intro t ht
    simpa using abs_nonpos_iff.mp ((hq t ht).trans hr)
  rw [hzero, eval_zero, hr.antisymm hn, zero_mul]

end Rati.Math.Extrapolation
