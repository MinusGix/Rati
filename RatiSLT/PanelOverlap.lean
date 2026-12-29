/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SinglePrecision
import RatiSLT.TwoReportGates
import RatiSLT.LogitHellinger

/-! # Finite-sample overlap for two homogeneous populations

Under a point mass every action is independent, even within
each person's record. The log affinity is bounded in terms of
the total squared mismatch over actions. No assumption about
the size, sign or asymptotics of the mismatches is needed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments Real
open scoped ENNReal Topology

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ} {μ ν : Population} {a : Fin n → ℝ}
open TwoReports

def Schedule.actionBudget (S : Schedule) :=
  signBudget (fun i => S.N i * S.m i) S.d

theorem Schedule.actionBudget_nonneg (S : Schedule) (n : ℕ) : 0 ≤ S.actionBudget n :=
  signBudget_nonneg _ _ _

theorem actionBudget_one (N : ℕ → ℕ) (d : ℕ → ℝ) : (oneSign N d).actionBudget = signBudget N d := by
  simp [Schedule.actionBudget]

theorem records_point (m : ℕ) (d : ℝ) (x : Signal) :
    (records m d).population (point x) = (choice (d * x.val)).iid m := by
  ext w
  exact integral_dirac (fun z => (records m d).law z w) x

theorem panel_point_affinity (S : Schedule) (i : ℕ) (x y : Signal) :
    bhattacharyya (S.experiments i (point x)) (S.experiments i (point y)) =
      exp (-(S.N i * S.m i : ℕ) * midpointLoss (S.d i * x.val) (S.d i * y.val)) := by
  rw [Schedule.experiments, Schedule.experiments, records_point, records_point,
    bhattacharyya_iid, bhattacharyya_iid, affinity_choice, ← pow_mul, ← exp_nat_mul,
    Nat.mul_comm]
  congr 1
  ring

theorem pooled_point_affinity (S : Schedule) (n : ℕ) (x y : Signal) :
    exp (-(S.actionBudget n * (y.val - x.val) ^ 2 / 8)) ≤
      bhattacharyya (S.pooled n (point x)) (S.pooled n (point y)) := by
  unfold Schedule.pooled accumulated Schedule.actionBudget signBudget
  rw [Finset.sum_mul, Finset.sum_div, ← Finset.sum_neg_distrib, exp_sum, affinity_pi]
  refine Finset.prod_le_prod₀ (fun _ _ => (exp_pos _).le) fun i _ => ?_
  rw [panel_point_affinity, exp_le_exp]
  have h := mul_le_mul_of_nonneg_left (midpointLoss_upper (S.d i * x.val) (S.d i * y.val))
    (Nat.cast_nonneg (α := ℝ) (S.N i * S.m i))
  linarith only [h]

theorem pooled_point_overlap (S : Schedule) (n : ℕ) (x y : Signal) :
    exp (-(S.actionBudget n * (y.val - x.val) ^ 2 / 4)) / 2 ≤
      1 - tvDist (S.pooled n (point x)) (S.pooled n (point y)) := by
  have h := (pooled_point_affinity S n x y).trans (ProbDist.affinity_overlap _ _)
  have hu := pow_le_pow_left₀ (exp_pos _).le h 2
  rw [mul_pow, sq_sqrt (sub_nonneg.mpr (tvDist_le_one _ _)), sq_sqrt (by norm_num),
    sq, ← exp_add] at hu
  rw [div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  exact le_trans (le_of_eq (congrArg exp (by ring))) hu

theorem noiseScale_cost {B : ℝ} (h : 0 ≤ B) : B * noiseScale B ^ 2 ≤ 1 := by
  rw [noiseScale_sq h, ← div_eq_mul_inv, div_le_one (by positivity)]
  linarith

end Rati.SLT.DiscountProbe.FreshPanel
