/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledOrders
import Rati.Learning.ProductError

/-! # A linear score from one sign per person

Over arbitrary panel sizes, allow each panel its own weight.
The variance cost is the sum of squared weights over people.
The bias is controlled by approximating the identity function
with the corresponding combination of response curves.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily Experiments Real
open scoped ENNReal Topology

variable {N : ℕ → ℕ} {d : ℕ → ℝ} {n : ℕ} {μ ν : Population} {a : Fin n → ℝ}

abbrev oneSign (N : ℕ → ℕ) (d : ℕ → ℝ) : Schedule where
  N := N
  m _ := 1
  d := d

def weightedSigns (N : ℕ → ℕ) (d : ℕ → ℝ) (a : Fin n → ℝ)
    (w : (oneSign N d).Retained n) :=
  ∑ i : Fin n, ∑ j : Fin (N i), a i * sign (w i j (0 : Fin 1))

def weightCost (N : ℕ → ℕ) (a : Fin n → ℝ) := ∑ i : Fin n, (N i : ℝ) * a i ^ 2

def responseSum (N : ℕ → ℕ) (d : ℕ → ℝ) (a : Fin n → ℝ) (x : Signal) :=
  ∑ i : Fin n, (N i : ℝ) * (a i * tanh (d i * x.val))

theorem weightedSigns_variance (N : ℕ → ℕ) (d : ℕ → ℝ) (a : Fin n → ℝ) (μ : Population) :
    let p := (oneSign N d).pooled n μ
    let g := weightedSigns N d a
    p.expect (fun w => (g w - p.expect g) ^ 2) ≤ weightCost N a := by
  let q (i : Fin n) := (records 1 (d i)).population μ
  let g (i : Fin n) (w : Row 1) := a i * sign (w 0)
  let t (i : Fin n) (w : Fin (N i) → Row 1) := ∑ j, g i (w j)
  let p (i : Fin n) := (q i).iid (N i)
  refine (ProbDist.variance_pi_sum p t).trans_le (Finset.sum_le_sum (fun i _ => ?_))
  have h := (q i).variance_iid_sum (g i) (N i)
  simpa only [g, mul_pow, sign_sq, mul_one, ProbDist.expect_const] using h

theorem single_average (μ : Population) (d : ℝ) :
    ((records 1 d).population μ).expect (fun w => sign (w 0)) =
      ∫ x, tanh (d * x.val) ∂(μ : Measure Signal) := by
  have h (x : Signal) : ((records 1 d).law x).expect (fun w => sign (w 0)) =
      tanh (d * x.val) :=
    (ProbDist.expect_pi_eval (fun _ : Fin 1 => choice (d * x.val)) 0 sign).trans (expect_sign _)
  rw [population, average_expect]
  simp_rw [h]

theorem weightedSigns_mean (N : ℕ → ℕ) (d : ℕ → ℝ) (a : Fin n → ℝ) (μ : Population) :
    ((oneSign N d).pooled n μ).expect (weightedSigns N d a) =
      populationMean (responseSum N d a) μ := by
  let q (i : Fin n) := (records 1 (d i)).population μ
  let g (i : Fin n) (w : Row 1) := a i * sign (w 0)
  let t (i : Fin n) (w : Fin (N i) → Row 1) := ∑ j, g i (w j)
  let p (i : Fin n) := (q i).iid (N i)
  have hi (i : Fin n) : Integrable (fun x => (N i : ℝ) * (a i * tanh (d i * x.val)))
      (μ : Measure Signal) := by
    have ht : Integrable (fun x => tanh (d i * x.val)) (μ : Measure Signal) := by
      simpa only [pow_one] using linked_integrable (d i) 1 μ
    exact (ht.const_mul _).const_mul _
  refine (ProbDist.expect_pi_sum p t).trans ?_
  unfold populationMean responseSum
  rw [integral_finsetSum _ fun i _ => hi i]
  refine Finset.sum_congr rfl fun i _ => ?_
  unfold t p
  rw [ProbDist.iid, ProbDist.expect_pi_sum _ (fun _ => g i), Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, integral_const_mul, integral_const_mul]
  simp only [g, q, ProbDist.expect_const_mul, single_average]

theorem weightedSigns_error {b : ℝ}
    (hb : ∀ x, |responseSum N d a x - x.val| ≤ b) (μ : Population) :
    ((oneSign N d).pooled n μ).expect (fun w => |weightedSigns N d a w - moment 1 μ|) ≤
      √(weightCost N a) + b := by
  refine ProbDist.expect_abs_error _ _ (weightedSigns_variance N d a μ) ?_
  rw [weightedSigns_mean, moment, populationMean, populationMean]
  have hi : Integrable (responseSum N d a) (μ : Measure Signal) := by
    refine integrable_finsetSum _ fun i _ => ?_
    have ht : Integrable (fun x => tanh (d i * x.val)) (μ : Measure Signal) := by
      simpa only [pow_one] using linked_integrable (d i) 1 μ
    exact (ht.const_mul _).const_mul _
  rw [← integral_sub hi (power_integrable _ _), ← Real.norm_eq_abs]
  have he (x) : ‖responseSum N d a x - power 1 x‖ ≤ b := by
    simpa only [power, pow_one, Real.norm_eq_abs] using hb x
  simpa only [probReal_univ, mul_one] using
    norm_integral_le_of_norm_le_const (μ := (μ : Measure Signal)) (.of_forall he)

end Rati.SLT.DiscountProbe.FreshPanel
