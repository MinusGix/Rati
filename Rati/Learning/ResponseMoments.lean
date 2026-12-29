/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.TriangularRecovery
import Rati.Learning.ObservableOrder
import Rati.Learning.ScoreGrowth

/-! # Fitting the response near zero by weighted action moments

At order k multiply the action by the k-th power of the input.
The error scale budgets for the stochastic contrast, the Taylor
remainder of the mean response, and a fixed denominator offset.
The scale and all loadings use only the input sequence.
-/

noncomputable section
namespace Rati.Learning.ProbeResponse
open Filter Set Triangular Occupation Real
open scoped Topology

variable {d z u v : ℕ → ℝ} {f : ℝ → ℝ} {k n m : ℕ} {c t : ℝ}

def weight (d : ℕ → ℝ) (k i : ℕ) := (d i ^ k) ^ 2

def clock (d : ℕ → ℝ) (k n : ℕ) := 2 + mass (weight d k) n

def bias (d : ℕ → ℝ) (k n : ℕ) :=
  ∑ i ∈ Finset.range n, weight d k i * |d i|

def envelope (t : ℝ) := √(t * (1 + log t))

theorem clock_ge (d : ℕ → ℝ) (k n : ℕ) : 2 ≤ clock d k n :=
  le_add_of_nonneg_right (mass_nonneg (fun _ => sq_nonneg _) _)

theorem clock_pos (d : ℕ → ℝ) (k n : ℕ) : 0 < clock d k n :=
  zero_lt_two.trans_le (clock_ge d k n)

theorem bias_nonneg (d : ℕ → ℝ) (k n : ℕ) : 0 ≤ bias d k n :=
  Finset.sum_nonneg fun _ _ => mul_nonneg (sq_nonneg _) (abs_nonneg _)

theorem envelope_nonneg (t : ℝ) : 0 ≤ envelope t := sqrt_nonneg _

theorem envelope_bound {y : ℝ} (ht : 2 ≤ t) (hc : 0 ≤ c)
    (hy : y ^ 2 ≤ t * (c + 3 * log (log t))) :
    |y| ≤ √(c + 3) * envelope t := by
  have hp := zero_lt_two.trans_le ht
  have hh := Real.log_nonneg (one_lt_two.le.trans ht)
  rw [← Real.sqrt_sq_eq_abs, envelope, ← Real.sqrt_mul (by positivity), mul_left_comm]
  refine Real.sqrt_le_sqrt (hy.trans (mul_le_mul_of_nonneg_left ?_ hp.le))
  nlinarith only [Real.log_le_self hh, mul_nonneg hc hh]

theorem envelope_sublinear : Tendsto (fun t : ℝ => envelope t / t) atTop (𝓝 0) := by
  have he := ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop)).add
    Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero
  simp only [id_eq, add_zero, ← add_div] at he
  have ht := he.sqrt
  rw [Real.sqrt_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with t ht
  have hp := zero_lt_one.trans ht
  have hl := Real.log_nonneg ht.le
  rw [show (1 + log t) / t = t * (1 + log t) / t ^ 2 by field_simp,
    Real.sqrt_div (by positivity), Real.sqrt_sq hp.le]
  rfl

theorem visible.weights (h : visible d k) : Weights (weight d k) :=
  ⟨fun _ => sq_nonneg _, (not_summable_iff_tendsto_nat_atTop_of_nonneg
    (fun i => sq_nonneg (d i ^ k))).mp h⟩

theorem visible.clock_top (h : visible d k) : Tendsto (clock d k) atTop atTop :=
  tendsto_atTop_add_const_left _ _ h.weights.top

theorem visible.bias_limit (h : visible d k) (hd : Tendsto d atTop (𝓝 0)) :
    Tendsto (fun n => bias d k n / clock d k n) atTop (𝓝 0) := by
  have ht := h.weights.mean_zero (show Tendsto (fun i => |d i|) atTop (𝓝 0) by
    simpa using hd.abs)
  refine squeeze_zero_norm' ?_ ht
  filter_upwards [h.weights.positive] with n hn
  rw [Real.norm_of_nonneg (div_nonneg (bias_nonneg _ _ _) (clock_pos _ _ _).le)]
  exact div_le_div_of_nonneg_left (bias_nonneg _ _ _) hn (le_add_of_nonneg_left zero_le_two)

/-- The signed observations z enter only the right-hand side. -/
def moments (d z : ℕ → ℝ) : System where
  obs k n := (∑ i ∈ Finset.range n, d i ^ k * z i) / clock d k n
  scale k n := (1 + envelope (clock d k n) + bias d k n) / clock d k n
  loading k j n := (∑ i ∈ Finset.range n, d i ^ k * d i ^ (j : ℕ)) / clock d k n
  nonneg _ _ := div_nonneg (add_nonneg (add_nonneg zero_le_one
    (envelope_nonneg _)) (bias_nonneg _ _ _)) (clock_pos _ _ _).le

theorem visible.scale_limit (h : visible d k) (hd : Tendsto d atTop (𝓝 0)) (z : ℕ → ℝ) :
    Tendsto ((moments d z).scale k) atTop (𝓝 0) := by
  have he := ((h.clock_top.const_div_atTop 1).add
    (envelope_sublinear.comp h.clock_top)).add (h.bias_limit hd)
  simpa only [moments, add_div, Function.comp_def, add_zero] using he

theorem moments_fit_congr (hd : ∀ i < n, d i = u i) (hz : ∀ i < n, z i = v i) (k : ℕ) :
    (moments d z).fit n k = (moments u v).fit n k := by
  have ht {m : ℕ} (hm : m ≤ n) (f : ℝ → ℝ) :
      ∑ i ∈ Finset.range m, f (d i) = ∑ i ∈ Finset.range m, f (u i) :=
    Finset.sum_congr rfl fun i hi => congrArg f (hd i (lt_of_lt_of_le
      (Finset.mem_range.mp hi) hm))
  have hc (k m : ℕ) (hm : m ≤ n) : clock d k m = clock u k m :=
    congrArg (2 + ·) (ht hm (fun x => (x ^ k) ^ 2))
  apply System.fit_congr
  · intro k m hm
    simp only [moments, hc k m hm]
    congr 1
    exact Finset.sum_congr rfl fun i hi => by
      have he := (Finset.mem_range.mp hi).trans_le hm
      rw [hd i he, hz i he]
  · intro k m hm
    have he : bias d k m = bias u k m := ht hm (fun x => (x ^ k) ^ 2 * |x|)
    simp only [moments, hc k m hm, he]
  intro k j m hm
  simp only [moments, hc k m hm]
  exact congrArg (· / clock u k m) (ht hm (fun x => x ^ k * x ^ (j : ℕ)))

end Rati.Learning.ProbeResponse
