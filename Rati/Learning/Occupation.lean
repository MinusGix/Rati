/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.SpecificLimits.Normed

/-! # Weighted occupation along an infinite record

Weights may vanish on arbitrarily long intervals. Means use observations
0 through n-1 and are zero when their total weight is zero.
-/

noncomputable section
namespace Rati.Learning.Occupation
open Filter Set Finset
open scoped Topology

variable {w f g z t e : ℕ → ℝ} {n k : ℕ} {a b c : ℝ}

def mass (w : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, w i

def mean (w f : ℕ → ℝ) (n : ℕ) := (∑ i ∈ range n, w i * f i) / mass w n

open Classical in
def fraction (w : ℕ → ℝ) (p : ℕ → Prop) (n : ℕ) :=
  mean w (fun i => if p i then 1 else 0) n

theorem mass_succ (w : ℕ → ℝ) (n : ℕ) : mass w (n + 1) = mass w n + w n :=
  sum_range_succ _ _

theorem mass_nonneg (hw : ∀ i, 0 ≤ w i) (n : ℕ) : 0 ≤ mass w n :=
  sum_nonneg fun i _ => hw i

structure Weights (w : ℕ → ℝ) : Prop where
  nonneg : ∀ i, 0 ≤ w i
  top : Tendsto (mass w) atTop atTop

theorem mean_sub (w f g : ℕ → ℝ) (n : ℕ) :
    mean w (fun i => f i - g i) n = mean w f n - mean w g n := by
  simp only [mean, mul_sub, sum_sub_distrib, sub_div]

theorem mean_mul (w f : ℕ → ℝ) (c : ℝ) (n : ℕ) :
    mean w (fun i => c * f i) n = c * mean w f n := by
  simp only [mean, mul_left_comm _ c, ← mul_sum, mul_div_assoc]

theorem mean_mono (hw : ∀ i, 0 ≤ w i) (h : ∀ i, f i ≤ g i) (n : ℕ) :
    mean w f n ≤ mean w g n :=
  div_le_div_of_nonneg_right (sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (h i) (hw i))
    (mass_nonneg hw n)

theorem fraction_mono (hw : ∀ i, 0 ≤ w i) {p q : ℕ → Prop}
    (h : ∀ i, p i → q i) (n : ℕ) : fraction w p n ≤ fraction w q n := by
  apply mean_mono hw
  intro i
  split_ifs with hp hq hq
  · exact le_rfl
  · exact (hq (h i hp)).elim
  · exact zero_le_one
  exact le_rfl

theorem fraction_mem (hw : ∀ i, 0 ≤ w i) (p : ℕ → Prop) (n : ℕ) :
    fraction w p n ∈ Icc (0 : ℝ) 1 := by
  have hh := mass_nonneg hw n
  by_cases h : mass w n = 0
  · simp [fraction, mean, h]
  constructor
  · exact div_nonneg (sum_nonneg fun i _ => mul_nonneg (hw i) (by dsimp only; split <;> simp)) hh
  apply (div_le_one (hh.lt_of_ne (Ne.symm h))).mpr
  exact sum_le_sum fun i _ => mul_le_of_le_one_right (hw i) (by dsimp only; split <;> simp)

/-- A tail bound on increments yields an affine bound on partial sums. -/
theorem accumulate {F : ℕ → ℝ} (h : ∀ᶠ i in atTop, F (i + 1) - F i ≤ c * w i) :
    ∃ C : ℝ, ∀ᶠ n in atTop, F n ≤ C + c * mass w n := by
  obtain ⟨k, hk⟩ := eventually_atTop.mp h
  refine ⟨F k - c * mass w k, ?_⟩
  filter_upwards [eventually_ge_atTop k] with n hn
  induction n, hn using Nat.le_induction with
  | base => exact (sub_add_cancel _ _).symm.le
  | succ n hn ih =>
    rw [mass_succ, mul_add]
    linarith only [ih, hk n hn]

namespace Weights

variable (hw : Weights w)
include hw

theorem positive : ∀ᶠ n in atTop, 0 < mass w n := hw.top.eventually (eventually_gt_atTop _)

theorem mean_const (c : ℝ) : Tendsto (mean w (fun _ => c)) atTop (𝓝 c) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [hw.positive] with n hn
  rw [mean, ← sum_mul, ← mass, mul_div_cancel_left₀ _ hn.ne']

theorem negligible {F : ℕ → ℝ}
    (h : ∀ ε > (0 : ℝ), ∀ᶠ i in atTop, |F (i + 1) - F i| ≤ ε * w i) :
    Tendsto (fun n => F n / mass w n) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  obtain ⟨C, hc⟩ := accumulate (F := fun i => |F i|) ((h _ (half_pos hε)).mono fun i hi =>
    (abs_sub_abs_le_abs_sub _ _).trans hi)
  have hh := (tendsto_const_nhds (x := C)).div_atTop hw.top
  filter_upwards [hw.positive, hc, hh.eventually (gt_mem_nhds (half_pos hε))] with n hn hd he
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hn, div_lt_iff₀ hn]
  rw [div_lt_iff₀ hn] at he
  linarith only [hd, he]

theorem mean_zero (h : Tendsto f atTop (𝓝 0)) : Tendsto (mean w f) atTop (𝓝 0) := by
  apply hw.negligible (F := fun n => ∑ i ∈ range n, w i * f i)
  intro ε hε
  filter_upwards [Metric.tendsto_nhds.mp h ε hε] with i hi
  rw [Real.dist_eq, sub_zero] at hi
  rw [sum_range_succ, add_sub_cancel_left, abs_mul, abs_of_nonneg (hw.nonneg i), mul_comm]
  exact mul_le_mul_of_nonneg_right hi.le (hw.nonneg i)

theorem mean_tendsto (h : Tendsto f atTop (𝓝 c)) : Tendsto (mean w f) atTop (𝓝 c) := by
  have he := h.sub_const c
  rw [sub_self] at he
  have hh := (hw.mean_zero he).add (hw.mean_const c)
  rw [zero_add] at hh
  simpa only [mean_sub, sub_add_cancel] using hh

end Weights
end Rati.Learning.Occupation
