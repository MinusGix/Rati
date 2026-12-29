/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LogClock

/-! # Transferring moment limits between clocks

A change in sampling weights may depend on the entire observed
path. We need agreement only after summation against each power
of the standardized score. Separately, factors tending to one
may modify either the weights or the scale of the score.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset Real
open scoped Topology

variable {w v f g z y t e r s : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}

theorem mean_cauchy (hw : ∀ i, 0 ≤ w i) (f g : ℕ → ℝ) (n : ℕ) :
    mean w (fun i => f i * g i) n ^ 2 ≤
      mean w (fun i => f i ^ 2) n * mean w (fun i => g i ^ 2) n := by
  rw [mean, mean, mean, div_pow, div_mul_div_comm, ← sq]
  refine div_le_div_of_nonneg_right (sum_sq_le_sum_mul_sum_of_sq_le_mul _
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _))
    (fun i _ => mul_nonneg (hw i) (sq_nonneg _)) ?_) (sq_nonneg _)
  intro i _
  exact le_of_eq (by ring)

theorem Weights.mean_mul_zero (hw : Weights w)
    (hf : Tendsto (mean w (fun i => f i ^ 2)) atTop (𝓝 a))
    (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (mean w (fun i => f i * g i)) atTop (𝓝 0) := by
  have hh := hg.pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at hh
  have ht := (hf.mul (hw.mean_zero hh)).sqrt
  rw [mul_zero, sqrt_zero] at ht
  refine squeeze_zero_norm (fun n => ?_) ht
  rw [Real.norm_eq_abs, ← Real.sqrt_sq_eq_abs]
  exact sqrt_le_sqrt (mean_cauchy hw.nonneg _ _ _)

namespace HasNormalMoments

theorem rescale_mean (h : HasNormalMoments w z) (hw : Weights w)
    (hr : Tendsto r atTop (𝓝 1)) (k : ℕ) :
    Tendsto (mean w (fun i => z i ^ k * r i)) atTop (𝓝 (moment k)) := by
  have he := hr.sub_const 1
  rw [sub_self] at he
  have hm := h (k * 2)
  simp only [pow_mul] at hm
  have ht := (hw.mean_mul_zero (f := fun i => z i ^ k) hm he).add (h k)
  rw [zero_add] at ht
  refine ht.congr fun n => ?_
  simp only [mul_sub, mul_one, mean_sub, sub_add_cancel]

/-- Matching raw moments, including order zero, determines the
normalization even when the new total weight differs. -/
theorem of_relative (hw : Weights w) (hv : ∀ i, 0 ≤ v i)
    (h : ∀ k : ℕ, Tendsto (fun n => (∑ i ∈ range n, v i * y i ^ k) / mass w n)
      atTop (𝓝 (moment k))) : Weights v ∧ HasNormalMoments v y := by
  have he : Tendsto (fun n => mass v n / mass w n) atTop (𝓝 1) := by
    simpa only [pow_zero, mul_one, mass, moment] using h 0
  have ht : Tendsto (mass v) atTop atTop := by
    refine (he.pos_mul_atTop zero_lt_one hw.top).congr' ?_
    filter_upwards [hw.positive] with n hn
    exact div_mul_cancel₀ _ hn.ne'
  refine ⟨⟨hv, ht⟩, fun k => ?_⟩
  have hm := (h k).div he one_ne_zero
  rw [div_one] at hm
  refine hm.congr' ?_
  filter_upwards [hw.positive] with n hn
  rw [Pi.div_apply, div_div_div_cancel_right₀ hn.ne']
  rfl

theorem rescale (h : HasNormalMoments w z) (hw : Weights w)
    (hv : ∀ i, 0 ≤ v i) (hr : Tendsto r atTop (𝓝 1)) (hs : Tendsto s atTop (𝓝 1))
    (hv' : ∀ᶠ i in atTop, v i = w i * r i) (hy : ∀ᶠ i in atTop, y i = z i * s i) :
    Weights v ∧ HasNormalMoments v y := by
  apply of_relative hw hv
  intro k
  have ht := hr.mul (hs.pow k)
  rw [one_pow, mul_one] at ht
  let F (n : ℕ) := (∑ i ∈ range n, v i * y i ^ k) -
    ∑ i ∈ range n, w i * (z i ^ k * (r i * s i ^ k))
  have hm : Tendsto (fun n => F n / mass w n) atTop (𝓝 0) := by
    apply hw.negligible
    intro ε hε
    filter_upwards [hv', hy] with i hi hj
    have he : F (i + 1) - F i = 0 := by
      unfold F
      rw [sum_range_succ, sum_range_succ, hi, hj, mul_pow]
      ring
    rw [he, abs_zero]
    exact mul_nonneg hε.le (hw.nonneg i)
  have hh := hm.add (h.rescale_mean hw ht k)
  rw [zero_add] at hh
  refine hh.congr fun n => ?_
  unfold F
  rw [sub_div, mean, sub_add_cancel]

end HasNormalMoments


namespace LogClock
variable (h : LogClock t e)
include h

theorem correction : Tendsto (fun i => 1 + excess e i) atTop (𝓝 1) := by
  have he : Tendsto (excess e) atTop (𝓝 0) := by
    refine squeeze_zero_norm (fun i => ?_) (tendsto_const_nhds (x := 1) |>.div_atTop h.grow)
    rw [Real.norm_eq_abs]
    refine (excess_bound e i).trans ?_
    rw [← sq, abs_of_nonneg (sq_nonneg _), le_div_iff₀ (h.pos i), mul_comm]
    exact h.bounded i
  simpa only [add_zero] using he.const_add 1

theorem replace_tick (hm : HasNormalMoments (tick e) z) (hv : ∀ i, 0 ≤ v i)
    (hd : ∀ k : ℕ, Tendsto
      (fun n => (∑ i ∈ range n, z i ^ k * (e i ^ 2 - v i)) / mass (tick e) n)
      atTop (𝓝 0)) : Weights v ∧ HasNormalMoments v z := by
  apply HasNormalMoments.of_relative h.weights hv
  intro k
  have hh := (hm.rescale_mean h.weights h.correction k).sub (hd k)
  rw [sub_zero] at hh
  refine hh.congr fun n => ?_
  rw [mean, ← sub_div, ← sum_sub_distrib]
  refine congrArg (· / _) (sum_congr rfl fun i _ => ?_)
  rw [mul_left_comm, tick_mul]
  ring

end LogClock

end Rati.Learning.Occupation
