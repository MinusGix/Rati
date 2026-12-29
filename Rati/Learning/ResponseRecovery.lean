/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ResponseMoments

/-! # Simultaneous recovery of all visible Taylor coefficients

The estimator takes a prefix of real inputs and noisy outputs.
The proof is deterministic. It requires bounded fluctuations of
weighted moments on a single path, up to an unknown constant.
-/

noncomputable section
namespace Rati.Learning.ProbeResponse
open Filter Set Triangular Occupation Real
open scoped Topology

variable {d z u v : ℕ → ℝ} {f : ℝ → ℝ} {k n m : ℕ} {c t : ℝ}
variable {a : ℕ → ℝ} {B : ℝ}

def coefficient (f : ℝ → ℝ) (k : ℕ) := iteratedDeriv k f 0 / k.factorial

def remainder (f : ℝ → ℝ) (a : ℕ → ℝ) (k : ℕ) (t : ℝ) :=
  f t - ∑ j ∈ Finset.range (k + 1), t ^ j * a j

def noise (d z : ℕ → ℝ) (f : ℝ → ℝ) (k n : ℕ) :=
  ∑ i ∈ Finset.range n, d i ^ k * (z i - f (d i))

def controlled (d z : ℕ → ℝ) (f : ℝ → ℝ) (k : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ n, |noise d z f k n| ≤ C * envelope (clock d k n)

theorem remainder_bound (hd : Tendsto d atTop (𝓝 0)) (hf : AnalyticAt ℝ f 0) (k : ℕ) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ i, |remainder f (coefficient f) k (d i)| ≤ B * |d i| ^ (k + 1) := by
  obtain ⟨g, hg, he⟩ := hf.exists_eq_sum_add_pow_mul (k + 1)
  obtain ⟨B, hb⟩ := (hg.continuousAt.tendsto.comp hd).abs.bddAbove_range
  have hu (i : ℕ) : |g (d i)| ≤ B := hb (mem_range_self i)
  refine ⟨B, (abs_nonneg _).trans (hu 0), fun i => ?_⟩
  rw [remainder, he, smul_eq_mul]
  simp only [smul_eq_mul, div_mul_eq_mul_div, coefficient, ← mul_div_assoc, add_sub_cancel_left]
  rw [abs_mul, abs_pow, mul_comm]
  exact mul_le_mul_of_nonneg_right (hu i) (by positivity)

theorem residual_identity (d z : ℕ → ℝ) (f : ℝ → ℝ) (a : ℕ → ℝ) (k n : ℕ) :
    (moments d z).residual a k n =
      (noise d z f k n + (∑ i ∈ Finset.range n, d i ^ k * remainder f a k (d i)) -
        2 * a k) / clock d k n := by
  have he : (∑ j : Fin k, (∑ i ∈ Finset.range n, d i ^ k * d i ^ (j : ℕ)) * a j) =
      ∑ i ∈ Finset.range n, d i ^ k * (∑ j ∈ Finset.range k, d i ^ j * a j) := by
    rw [Fin.sum_univ_eq_sum_range (fun j => (∑ i ∈ Finset.range n, d i ^ k * d i ^ j) * a j)]
    simp only [Finset.sum_mul, Finset.mul_sum, mul_assoc]
    rw [Finset.sum_comm]
  have ht : 0 < clock d k n := clock_pos _ _ _
  have hu (w : Fin k → ℝ) : ∑ i, w i / clock d k n = (∑ i, w i) / clock d k n := by
    simp only [div_eq_mul_inv, Finset.sum_mul]
  simp only [System.residual, moments, div_mul_eq_mul_div, hu, he]
  rw [← sub_div, div_sub' ht.ne', div_left_inj₀ ht.ne']
  simp only [noise, remainder, Finset.sum_range_succ _ k, mul_sub, mul_add,
    Finset.sum_sub_distrib, Finset.sum_add_distrib, clock, mass, weight, add_mul, Finset.sum_mul,
    sq, ← mul_assoc]
  ring

theorem aggregate_remainder (h : ∀ i, |remainder f a k (d i)| ≤ B * |d i| ^ (k + 1)) (n : ℕ) :
    |∑ i ∈ Finset.range n, d i ^ k * remainder f a k (d i)| ≤ B * bias d k n := by
  rw [bias, Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul]
  refine (mul_le_mul_of_nonneg_left (h i) (abs_nonneg _)).trans_eq ?_
  rw [pow_succ, ← abs_pow, weight, ← sq_abs (d i ^ k)]
  ring

theorem moment_accurate (h : controlled d z f k)
    (hr : ∀ i, |remainder f a k (d i)| ≤ B * |d i| ^ (k + 1)) (hb : 0 ≤ B) :
    (moments d z).accurate a k := by
  obtain ⟨C, hc, he⟩ := h
  let D := C + B + |2 * a k|
  have hc' : C ≤ D := by unfold D; linarith [abs_nonneg (2 * a k)]
  have hb' : B ≤ D := by unfold D; linarith [abs_nonneg (2 * a k)]
  have hd' : |2 * a k| ≤ D := by unfold D; linarith
  refine ⟨D, hc.trans hc', fun n => ?_⟩
  rw [residual_identity _ _ f, abs_div, abs_of_pos (clock_pos _ _ _)]
  simp only [moments, ← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (clock_pos _ _ _).le
  refine (abs_sub _ _).trans ?_
  rw [mul_add D, mul_add D, mul_one, add_assoc D, add_comm D]
  refine add_le_add ((abs_add_le _ _).trans (add_le_add ?_ ?_)) hd'
  · exact (he n).trans (mul_le_mul_of_nonneg_right hc' (envelope_nonneg _))
  exact (aggregate_remainder hr n).trans (mul_le_mul_of_nonneg_right hb' (bias_nonneg _ _ _))

theorem recover (hd : Tendsto d atTop (𝓝 0)) (hv : visible d k)
    (hc : ∀ j ≤ k, controlled d z f j)
    (hr : ∀ j ≤ k, ∃ B : ℝ, 0 ≤ B ∧ ∀ i,
      |remainder f a j (d i)| ≤ B * |d i| ^ (j + 1)) :
    Tendsto (fun n => ((moments d z).fit n k).value) atTop (𝓝 (a k)) := by
  refine System.fit_tendsto (x := a) (fun j hj => ?_)
    (fun j hj => (hv.lower hd hj).scale_limit hd z)
  obtain ⟨B, hb, he⟩ := hr j hj
  exact moment_accurate (hc j hj) he hb

theorem recover_analytic (hd : Tendsto d atTop (𝓝 0)) (hv : visible d k)
    (hf : AnalyticAt ℝ f 0) (hc : ∀ j, controlled d z f j) :
    Tendsto (fun n => ((moments d z).fit n k).value) atTop (𝓝 (coefficient f k)) :=
  recover hd hv (fun j _ => hc j) (fun j _ => remainder_bound hd hf j)

end Rati.Learning.ProbeResponse
