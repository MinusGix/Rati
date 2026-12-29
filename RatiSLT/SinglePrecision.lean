/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SingleScores

/-! # Precision of the mean from a retained series of single signs

A weight proportional to the mismatch gives a finite-sample
absolute error bound. The stochastic term depends on the sum
of squared mismatches and the bias on their fourth powers.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments Real
open scoped ENNReal Topology

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ} {μ ν : Population} {a : Fin n → ℝ}

def signBudget (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) :=
  ∑ i : Fin n, (N i : ℝ) * d i ^ 2

def fourthBudget (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) :=
  ∑ i : Fin n, (N i : ℝ) * d i ^ 4

def noiseScale (B : ℝ) := (√(1 + B))⁻¹

def directWeights (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) (i : Fin n) :=
  d i / (1 + signBudget N d n)

def meanError (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) :=
  noiseScale (signBudget N d n) + (1 + fourthBudget N d n) / (1 + signBudget N d n)

theorem signBudget_nonneg (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) :
    0 ≤ signBudget N d n := Finset.sum_nonneg fun _ _ => by positivity

theorem fourthBudget_nonneg (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) :
    0 ≤ fourthBudget N d n := Finset.sum_nonneg fun _ _ => by positivity

theorem noiseScale_pos {B : ℝ} (h : 0 ≤ B) : 0 < noiseScale B := by
  unfold noiseScale
  positivity

theorem noiseScale_le {B : ℝ} (h : 0 ≤ B) : noiseScale B ≤ 1 :=
  inv_le_one_of_one_le₀ (one_le_sqrt.mpr (le_add_of_nonneg_right h))

theorem noiseScale_sq {B : ℝ} (h : 0 ≤ B) : noiseScale B ^ 2 = (1 + B)⁻¹ := by
  rw [noiseScale, inv_pow, sq_sqrt (by positivity)]

theorem direct_variance (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) :
    √(weightCost N (directWeights N d n)) ≤ noiseScale (signBudget N d n) := by
  have h := signBudget_nonneg N d n
  have he : weightCost N (directWeights N d n) =
      signBudget N d n / (1 + signBudget N d n) ^ 2 := by
    simp only [weightCost, directWeights, div_pow, ← mul_div_assoc, ← Finset.sum_div]
    rfl
  rw [sqrt_le_iff, noiseScale_sq h, he]
  refine ⟨(noiseScale_pos h).le, ?_⟩
  field_simp
  linarith

theorem signed_remainder (d : ℝ) (x : Signal) :
    |d * tanh (d * x.val) - d ^ 2 * x.val| ≤ d ^ 4 := by
  rw [show d * tanh (d * x.val) - d ^ 2 * x.val =
    d * (tanh (d * x.val) - d * x.val) by ring, abs_mul]
  have hb : |d * x.val| ≤ |d| := by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (signal_bound x)
  refine (mul_le_mul_of_nonneg_left (Local.tanh_cubic _) (abs_nonneg d)).trans ?_
  have ht : (d * x.val) ^ 2 ≤ |d| ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hb 2
  refine (mul_le_mul_of_nonneg_left (mul_le_mul ht hb (abs_nonneg _) (by positivity))
    (abs_nonneg _)).trans_eq ?_
  rw [← show |d| ^ 4 = d ^ 4 from by rw [Even.pow_abs (by decide : Even 4)]]
  ring

theorem direct_bias (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) (x : Signal) :
    |responseSum N d (directWeights N d n) x - x.val| ≤
      (1 + fourthBudget N d n) / (1 + signBudget N d n) := by
  let f (i : Fin n) := d i * tanh (d i * x.val) - d i ^ 2 * x.val
  have hs : |∑ i, (N i.val : ℝ) * f i| ≤ fourthBudget N d n :=
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => by
      rw [abs_mul, Nat.abs_cast]
      exact mul_le_mul_of_nonneg_left (signed_remainder _ _) (Nat.cast_nonneg _))
  have he : responseSum N d (directWeights N d n) x - x.val =
      ((∑ i : Fin n, (N i : ℝ) * f i) - x.val) / (1 + signBudget N d n) := by
    have hp := signBudget_nonneg N d n
    rw [eq_div_iff (by positivity)]
    unfold responseSum directWeights
    rw [sub_mul, Finset.sum_mul, mul_add x.val, mul_one]
    conv => lhs; rhs; rhs; unfold signBudget; rw [Finset.mul_sum]
    rw [← sub_sub, sub_right_comm, ← Finset.sum_sub_distrib]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    unfold f
    field_simp
  have hp := signBudget_nonneg N d n
  rw [he, abs_div, abs_of_pos (by positivity : 0 < 1 + signBudget N d n)]
  apply div_le_div_of_nonneg_right _ (by positivity)
  exact (abs_sub _ _).trans ((add_le_add hs (signal_bound x)).trans_eq (add_comm _ _))

theorem direct_error (N : ℕ → ℕ) (d : ℕ → ℝ) (n : ℕ) (μ : Population) :
    ((oneSign N d).pooled n μ).expect (fun w =>
      |weightedSigns N d (directWeights N d n) w - moment 1 μ|) ≤ meanError N d n :=
  (weightedSigns_error (direct_bias N d n) μ).trans
    (add_le_add (direct_variance N d n) le_rfl)

end Rati.SLT.DiscountProbe.FreshPanel
