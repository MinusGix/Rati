/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.HuberGrid
import Rati.Learning.HuberPath
import Rati.Learning.UniformRare

/-! # How much information arrives near any one standardized level?

The grid is chosen at the final time. A single grid point then
works for every earlier time because the standardized width decreases.
-/

noncomputable section
namespace Rati.Learning.Huber
open Set Filter Real
open scoped Topology

variable {x y z h r d v u c : ℝ}
variable {s t a b : ℝ} {k m n : ℕ}
open Occupation HasLineBound
variable {S T D w Z : ℕ → ℝ} {M : ℝ → ℕ → ℝ} {i : ℕ}

def Near (s t a : ℝ) := 2 ≤ width t ∧ |s / √t - a| ≤ 1 / (4 * scale t)

theorem captures (ht : 2 ≤ t) (ha : Near s t a) (hb : |a - b| ≤ 1 / (4 * scale t))
    (hd : |d| ≤ 1) :
    gain (width t) (s - b * √t) d = d ^ 2 := by
  have hp := Real.sqrt_pos.mpr (zero_lt_two.trans_le ht)
  have hl := scale_pos ht
  have he : |s / √t - b| ≤ 1 / (2 * scale t) := by
    refine (abs_sub_le _ a _).trans ?_
    refine (add_le_add ha.2 hb).trans_eq ?_
    field_simp
    ring
  rw [div_sub' hp.ne', mul_comm (√t), abs_div, abs_of_pos hp, div_le_iff₀ hp] at he
  have hu : 1 / (2 * scale t) * √t = width t / 2 := by rw [width]; ring
  rw [gain, ite_eq_left]
  linarith only [he, hu, ha.1, hd]

theorem near_level (ht : 2 ≤ t) (hs : s ^ 2 ≤ t * (4 * u)) (hu : scale t ≤ u)
    (ha : Near s t a) : |a| ≤ 3 * √u := by
  have hp := zero_lt_two.trans_le ht
  have hl := scale_pos ht
  have h₁ := (scale_ge ht).trans hu
  have h₂ : 1 / (4 * scale t) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [scale_ge ht]
  have h₃ : |s / √t| ≤ 2 * √u := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, div_pow, mul_pow, sq_sqrt hp.le,
      sq_sqrt (hl.le.trans hu), div_le_iff₀ hp]
    linarith only [hs]
  have h₄ := abs_sub_abs_le_abs_sub a (s / √t)
  rw [abs_sub_comm] at h₄
  have h₅ : 3 ≤ √u := (Real.le_sqrt' (by norm_num)).mpr (by linarith only [h₁])
  linarith only [h₄, h₅, h₃, h₂, ha.2]

private theorem size_bound (ht : 2 ≤ t) (hs : s ^ 2 ≤ t * (4 * scale t))
    (hm : v ^ 2 ≤ t * (256 * scale t)) (hb : |b| ≤ 4 * √(scale t)) (hu : 0 ≤ u) :
    2 * width t * (|s| + |v| + 2 * |b| * (√t - u) + width t / 2) ≤
      54 * t / √(scale t) := by
  have hp := zero_lt_two.trans_le ht
  have hl := scale_pos ht
  have h₁ : |s| ≤ 2 * (√(scale t) * √t) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, mul_pow, sq_sqrt hl.le,
      sq_sqrt hp.le]
    linarith only [hs]
  have h₂ : |v| ≤ 16 * (√(scale t) * √t) := by
    rw [← sq_le_sq₀ (abs_nonneg _) (by positivity), sq_abs, mul_pow, mul_pow, sq_sqrt hl.le,
      sq_sqrt hp.le]
    linarith only [hm]
  have h₃ : 2 * |b| * (√t - u) ≤ 8 * (√(scale t) * √t) := by
    linarith only [mul_le_mul_of_nonneg_right hb (sqrt_nonneg t),
      mul_nonneg (abs_nonneg b) hu]
  have h₄ : width t ≤ √(scale t) * √t := by
    have hr := root_ge ht
    rw [width]
    exact (div_le_self (sqrt_nonneg _) (by linarith only [scale_ge ht])).trans
      (le_mul_of_one_le_left (sqrt_nonneg _) (by linarith only [hr]))
  have h₅ : |s| + |v| + 2 * |b| * (√t - u) + width t / 2 ≤ 27 * (√(scale t) * √t) := by
    linarith only [h₁, h₂, h₃, h₄, width_pos ht]
  refine (mul_le_mul_of_nonneg_left h₅ (mul_nonneg zero_le_two (width_pos ht).le)).trans_eq ?_
  rw [width]
  field_simp
  rw [sq_sqrt hp.le, sq_sqrt hl.le]
  ring

structure GridPath (S T w D : ℕ → ℝ) (M : ℝ → ℕ → ℝ) : Prop where
  lower : ∀ i, 2 ≤ T i
  mono : Monotone T
  top : Tendsto T atTop atTop
  mass : ∀ n, Occupation.mass w n = T n - 2
  weights : ∀ i, w i = D i ^ 2
  step : ∀ i, |D i| ≤ 1
  initial : S 0 = 0
  start : ∀ b, M b 0 = 0
  path : ∀ b, Path b S (fun i => √(T i)) (fun i => width (T i)) (M b) D
  scores : ∃ C, ∀ n, S n ^ 2 ≤ T n * (C + 3 * log (log (T n)))
  grid : ∀ᶠ k in atTop, ∀ m < (k + 1) ^ 2, ∀ n,
    M (center k m) n ^ 2 ≤ T n * gridPenalty k (T n)

namespace GridPath
variable (hg : GridPath S T w D M)
include hg

theorem early_scores :
    ∀ᶠ n in atTop, ∀ i ≤ n, S i ^ 2 ≤ T i * (4 * scale (T n)) := by
  obtain ⟨C, hC⟩ := hg.scores
  filter_upwards [(scale_top.comp hg.top).eventually (eventually_ge_atTop C)] with n hn i hi
  refine (hC i).trans (mul_le_mul_of_nonneg_left ?_ (zero_le_two.trans (hg.lower i)))
  have he := scale_mono (hg.lower i) (hg.mono hi)
  change C ≤ scale (T n) at hn
  unfold scale at he hn ⊢
  linarith only [he, hn]

private theorem at_center (hb : |a - b| ≤ 1 / (4 * scale (T n))) :
    amount w (fun i => Near (S i) (T i) a) n ≤
      2 * width (T n) * (|S n| + |M b n| + 2 * |b| * (√(T n) - √(T 0)) + width (T n) / 2) := by
  have hh := (hg.path b).collect (i := 0) (k := n) (F := amount w (fun i => Near (S i) (T i) a))
  simp only [amount_zero, hg.initial, hg.start, sub_zero] at hh
  apply hh (Nat.zero_le _)
  intro i hi
  by_cases h : Near (S i) (T i) a
  · rw [amount_step w h, hg.weights, captures (hg.lower i) h _ (hg.step i)]
    exact hb.trans (one_div_le_one_div_of_le (by have := scale_pos (hg.lower i); positivity)
      (mul_le_mul_of_nonneg_left (scale_mono (hg.lower i) (hg.mono hi.2.le)) (by norm_num)))
  rw [amount_idle w h]
  exact gain_nonneg _ _ _

theorem count_bound : ∀ᶠ n in atTop, ∀ a,
    amount w (fun i => Near (S i) (T i) a) n ≤ 54 * T n / √(scale (T n)) := by
  filter_upwards [hg.early_scores, (mesh_top.comp hg.top).eventually hg.grid,
    (scale_top.comp hg.top).eventually (eventually_ge_atTop (overhead 2))] with n hs hm ho a
  have hp := zero_lt_two.trans_le (hg.lower n)
  by_cases ha : |a| ≤ 3 * √(scale (T n))
  · obtain ⟨m, hl, hu, hb⟩ := mesh_point (hg.lower n) ha
    have hv := (hm m hl n).trans (mul_le_mul_of_nonneg_left (grid_cap (hg.lower n) ho) hp.le)
    exact (hg.at_center hu).trans (size_bound (hg.lower n) (hs n le_rfl) hv hb (sqrt_nonneg _))
  have he : amount w (fun i => Near (S i) (T i) a) n = 0 := by
    apply Finset.sum_eq_zero
    intro i hi
    have hin := (Finset.mem_range.mp hi).le
    have hh : ¬ Near (S i) (T i) a :=
      fun h => ha (near_level (hg.lower i) (hs i hin) (scale_mono (hg.lower i) (hg.mono hin)) h)
    simp only [hh, ite_false, mul_zero]
  rw [he]
  positivity

theorem fraction_bound : ∀ᶠ n in atTop, ∀ a,
    fraction w (fun i => Near (S i) (T i) a) n ≤ 108 / √(scale (T n)) := by
  filter_upwards [hg.count_bound, hg.top.eventually (eventually_ge_atTop 4)] with n hh ht a
  have hp := scale_pos (hg.lower n)
  rw [fraction_eq, hg.mass, div_le_iff₀ (by linarith only [ht])]
  refine (hh a).trans ?_
  rw [div_mul_eq_mul_div]
  exact div_le_div_of_nonneg_right (by linarith only [ht]) (sqrt_nonneg _)

theorem uniform : UniformRare w (fun a i => Near (S i) (T i) a) := by
  intro ε he
  have hh := (tendsto_const_nhds (x := (108 : ℝ))).div_atTop
    (tendsto_sqrt_atTop.comp (scale_top.comp hg.top))
  filter_upwards [hg.fraction_bound, hh.eventually (gt_mem_nhds he)] with n hn ht a
  exact (hn a).trans_lt ht

/-- No fixed or retrospectively chosen absolute score level can hold
a positive fraction of information in these shrinking neighborhoods. -/
theorem abs_uniform (hw : Weights w) :
    UniformRare w (fun a i => |(|S i / √(T i)|) - a| ≤ 1 / (4 * scale (T i))) := by
  apply (hg.uniform.union hw (hg.uniform.map fun a => -a)).eventually_mono hw
  filter_upwards [(width_top.comp hg.top).eventually (eventually_ge_atTop 2)] with i hi a ha
  rcases le_total 0 (S i / √(T i)) with h | h
  · rw [abs_of_nonneg h] at ha
    exact Or.inl ⟨hi, ha⟩
  rw [abs_of_nonpos h, show -(S i / √(T i)) - a = -(S i / √(T i) - -a) by ring,
    abs_neg] at ha
  exact Or.inr ⟨hi, ha⟩

end GridPath

end Rati.Learning.Huber
