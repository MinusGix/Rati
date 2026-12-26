/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySymmetricRoot

/-!
# How fast can information fall as two marks grow?

Use separate concavity to compare with full disclosure, then the
geometric bound on the remaining information. This gives a uniform
bound of two bits per unit on the diagonal.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
open Real Set

variable (n : Noise) {x y r : ℝ}

/-- A secant to complete disclosure bounds every shorter secant. -/
theorem joint_line (hx : 0 < x) (lt : x < y) (hy : y < 1) (hr : r < 1) :
    (1-y) * joint n.p x r ≤ (1-x) * joint n.p y r := by
  have b : IsClosed {z | (y-x) * (joint n.p z r - joint n.p x r) ≤
      (z-x) * (joint n.p y r - joint n.p x r)} := by
    unfold joint left side entropy second
    exact isClosed_le (by fun_prop) (by fun_prop)
  have f := (joint_concave_left n hr).slope_anti (show x ∈ Ioo (0:ℝ) 1 from
    ⟨hx,lt.trans hy⟩)
  have h := closure_minimal (s := Ioo y 1) (t := _) (by
    intro z hz
    have u := f ⟨⟨hx.trans lt,hy⟩,lt.ne'⟩
      ⟨⟨(hx.trans lt).trans hz.1,hz.2⟩,(lt.trans hz.1).ne'⟩ hz.1.le
    rw [slope_def_field,slope_def_field,div_le_div_iff₀
      (sub_pos.mpr (lt.trans hz.1)) (sub_pos.mpr lt)] at u
    exact (mul_comm _ _).trans_le (u.trans_eq (mul_comm _ _))) b
  rw [closure_Ioo hy.ne] at h
  have a := h (right_mem_Icc.mpr hy.le)
  simp only [mem_ofPred_eq,joint_one] at a
  linarith only [a]

/-- On the less frequently marked side each unit of additional width
removes at most one bit of joint cost. -/
theorem joint_step (hx : 0 < x) (lt : x < y) (hy : y < 1) (xr : x ≤ r) (hr : r < 1) :
    joint n.p x r - joint n.p y r ≤ log 2 * (y-x) := by
  have ox := sub_pos.mpr (lt.trans hy)
  have sq : √((1-x)*(1-r)) ≤ 1-x := sqrt_le_iff.mpr ⟨ox.le,
    by rw [sq]; exact mul_le_mul_of_nonneg_left (sub_le_sub_left xr 1) ox.le⟩
  have j : joint n.p x r ≤ log 2 * (1-x) := by
    apply (silent_bound n (lt.trans hy) hr).trans
    have h : 0 < log 2 := log_pos (by norm_num)
    exact mul_le_mul (mul_le_of_le_one_left h.le (sub_le_self _ n.pos.le))
      sq (sqrt_nonneg _) h.le
  apply le_of_mul_le_mul_left _ ox
  linarith only [joint_line n hx lt hy hr,mul_le_mul_of_nonneg_left j (sub_nonneg.mpr lt.le)]

theorem joint_change (hx : 0 < x) (lt : x < y) (hy : y < 1) :
    joint n.p x x - joint n.p y y ≤ 2 * log 2 * (y-x) := by
  have a := joint_step n hx lt hy le_rfl (lt.trans hy)
  rw [joint_swap n.p y x] at a
  linarith only [a,joint_step n hx lt hy lt.le hy]

end Rati.Condensation.NoisyParity.Masks.Priority.Diagonal
