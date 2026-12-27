/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBudget

/-!
# The largest affordable marks for unequal budgets
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

variable (n : Noise) {l r q x y a b : ℝ}

theorem reply_nonneg (hx : x ≤ 1) (hy : y ∈ Icc (0 : ℝ) 1) : 0 ≤ left n.p x y := by
  have hp : 0 ≤ 1 - n.p := by linarith only [n.small]
  have h (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 1) : 0 ≤ binEntropy (z*y) :=
    binEntropy_nonneg (mul_nonneg hz.1 hy.1)
      ((mul_le_of_le_one_right hz.1 hy.2).trans hz.2)
  exact div_nonneg (add_nonneg (h n.p ⟨n.pos.le,by linarith only [n.small]⟩)
    (mul_nonneg (sub_nonneg.mpr hx) (h _ ⟨hp,by linarith only [n.pos]⟩))) (by norm_num)

theorem bit_reply (q : ℝ) : left n.p q 1 = (1-q/2) * binEntropy n.p := by
  rw [left,mul_one,mul_one,binEntropy_one_sub]
  ring

/-- Even for unequal budgets, both marks can be as large as possible
simultaneously. The second budget is spent first. -/
theorem corner_le (hl : 0 ≤ l) (hr : 0 ≤ r)
    (hx : x ∈ Icc (0 : ℝ) 1) (hy : y ∈ Icc (0 : ℝ) 1)
    (first : side n.p x ≤ r) (second : left n.p x y ≤ l) :
    x ≤ firstMark n r ∧ y ≤ fill n l (firstMark n r) := by
  have le := (first_greatest n hr).2 (show x ∈ _ from ⟨hx,first⟩)
  exact ⟨le,(fill_greatest n hl (firstMark n r)).2
    (show y ∈ _ from ⟨hy,(left_anti n le hy).trans second⟩)⟩

theorem joint_pos (hx : x < 1) (hy : y < 1) : 0 < joint n.p x y := by
  rw [← joint_one n.p y]
  exact joint_strict_left n hy hx.le (mem_Iic.mpr le_rfl) hx

/-- Equality of joint cost at a strictly interior upper corner forces
both coordinates. -/
theorem joint_forces (ha : a < 1) (hb : b < 1) (hx : x ≤ a) (hy : y ≤ b)
    (le : joint n.p x y ≤ joint n.p a b) : x = a ∧ y = b := by
  refine ⟨hx.eq_or_lt.resolve_right fun lt => ?_,hy.eq_or_lt.resolve_right fun lt => ?_⟩
  · exact le.not_gt ((joint_anti n le_rfl ha.le hy hb.le).trans_lt
      (joint_strict_left n (hy.trans_lt hb) (hx.trans ha.le) ha.le lt))
  exact le.not_gt ((joint_strict_right n ha (hy.trans hb.le) hb.le lt).trans_le
    (joint_anti n hx ha.le le_rfl (hy.trans hb.le)))

end Rati.Condensation.NoisyParity.Masks.Priority
