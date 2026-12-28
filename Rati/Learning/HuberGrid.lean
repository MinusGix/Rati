/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.HuberWidth
import Rati.Learning.UniformGrid

/-! # Covering the realized score range by a finite grid -/

noncomputable section
namespace Rati.Learning.Huber
open Set Filter Real
open scoped Topology

variable {x y z h r d v u c : ℝ}
variable {s t a b : ℝ} {k m n : ℕ}
open HasLineBound

def mesh (t : ℝ) := ⌈4 * scale t⌉₊

def center (k m : ℕ) := (m : ℝ) / k - k / 2

theorem mesh_top : Tendsto mesh atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [(scale_top.const_mul_atTop (by norm_num : (0 : ℝ) < 4)).eventually
    (eventually_ge_atTop (b : ℝ))] with t ht
  exact_mod_cast ht.trans (Nat.le_ceil (4 * scale t))

theorem grid_point (hk : 0 < (k : ℝ)) (ha : |a| ≤ (k : ℝ) / 2) :
    ∃ m < (k + 1) ^ 2, |a - center k m| ≤ 1 / (k : ℝ) := by
  let y := (a + k / 2) * k
  have hy : 0 ≤ y := mul_nonneg (by linarith only [(abs_le.mp ha).1]) hk.le
  have hm : ⌊y⌋₊ ≤ k ^ 2 := by
    apply Nat.floor_le_of_le
    rw [Nat.cast_pow, sq]
    exact mul_le_mul_of_nonneg_right (by linarith only [(abs_le.mp ha).2]) hk.le
  refine ⟨⌊y⌋₊, hm.trans_lt (Nat.pow_lt_pow_left (Nat.lt_succ_self _) (by decide)), ?_⟩
  have hu : 0 ≤ a - center k ⌊y⌋₊ := by
    rw [center, sub_nonneg, sub_le_iff_le_add, div_le_iff₀ hk]
    exact Nat.floor_le hy
  rw [abs_of_nonneg hu, center]
  have he := Nat.lt_floor_add_one y
  unfold y at he
  field_simp
  linarith only [he]

theorem root_ge (ht : 2 ≤ t) : 3 ≤ √(scale t) :=
  (Real.le_sqrt' (by norm_num)).mpr (by linarith only [scale_ge ht])

theorem mesh_point (ht : 2 ≤ t) (ha : |a| ≤ 3 * √(scale t)) :
    ∃ m < (mesh t + 1) ^ 2, |a - center (mesh t) m| ≤ 1 / (4 * scale t) ∧
      |center (mesh t) m| ≤ 4 * √(scale t) := by
  have hl : 4 * scale t ≤ (mesh t : ℝ) := Nat.le_ceil _
  have hp := scale_pos ht
  have hr := root_ge ht
  have hb : |a| ≤ (mesh t : ℝ) / 2 := by
    nlinarith only [ha, hr, hl, sq_sqrt hp.le]
  obtain ⟨m, hm, he⟩ := grid_point ((by positivity : 0 < 4 * scale t).trans_le hl) hb
  have hd := he.trans (one_div_le_one_div_of_le (by positivity) hl)
  have hu : 1 / (4 * scale t) ≤ 1 := by
    rw [div_le_one (by positivity)]
    linarith only [scale_ge ht]
  refine ⟨m, hm, hd, ?_⟩
  have hh := abs_sub_abs_le_abs_sub (center (mesh t) m) a
  rw [abs_sub_comm] at hh
  linarith only [hh, ha, hr, hd, hu]

theorem grid_cap (ht : 2 ≤ t) (ho : overhead 2 ≤ scale t) :
    gridPenalty (mesh t) t ≤ 256 * scale t := by
  have he : (mesh t : ℝ) < 4 * scale t + 1 :=
    Nat.ceil_lt_add_one (by have := scale_pos ht; positivity)
  have hl := log_le_self (show 0 ≤ (mesh t : ℝ) + 1 by positivity)
  have hh : log (log t) ≤ scale t := le_add_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 10)
  unfold gridPenalty
  linarith only [he, hl, hh, ho, scale_ge ht]

end Rati.Learning.Huber
