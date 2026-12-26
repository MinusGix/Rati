/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySilence

/-!
# Which bit should each flag target?

At fixed mark probabilities, targeting the same bit is best for positive
correlation. The joint comparison reduces to a derivative whose sign is
the sign of a product of the two miss probabilities.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

private def delta (a u k : ℝ) := negMulLog (a - u*k) - negMulLog (a + u*k)

private def contrast (u v k : ℝ) :=
  u*v * delta 1 1 k - v * delta (1-u) u k - u * delta (1-v) v k +
    delta ((1-u)*(1-v)) (u*v) k

private theorem contrast_eq (p u v : ℝ) :
    joint p (2*u) (2*v) - joint (1-p) (2*u) (2*v) = contrast u v (1-2*p) := by
  let k := 1-2*p
  have d : binEntropy (p * (2*v)) - binEntropy ((1-p) * (2*v)) =
      v * delta 1 1 k - 2*k * negMulLog v - delta (1-v) v k := by
    rw [binEntropy_eq_negMulLog_add_negMulLog_one_sub,
      binEntropy_eq_negMulLog_add_negMulLog_one_sub,delta,delta,
      show 1-p*(2*v) = 1-v+v*k by unfold k; ring,
      show 1-(1-p)*(2*v) = 1-v-v*k by unfold k; ring,
      show p*(2*v) = v*(1-1*k) by unfold k; ring,
      show (1-p)*(2*v) = v*(1+1*k) by unfold k; ring,
      negMulLog_mul v,negMulLog_mul v]
    ring
  have h : side (1-p) (2*u) = side p (2*u) := by
    rw [side,side,sub_sub_cancel,add_comm]
  have a : left p (2*u) (2*v) - left (1-p) (2*u) (2*v) =
      u * (v * delta 1 1 k - 2*k * negMulLog v - delta (1-v) v k) := by
    rw [← d,left,left,sub_sub_cancel]
    ring
  have b : entropy p (2*u) (2*v) - entropy (1-p) (2*u) (2*v) =
      v * delta (1-u) u k - 2*u*k * negMulLog v - delta ((1-u)*(1-v)) (u*v) k := by
    rw [entropy,entropy,
      show 1 - 2*u/2 - second p (2*u) (2*v) = (1-u)*(1-v)+u*v*k by
        unfold second k; ring,
      show 1 - 2*u/2 - second (1-p) (2*u) (2*v) = (1-u)*(1-v)-u*v*k by
        unfold second k; ring,
      show second p (2*u) (2*v) = v*(1-u-u*k) by unfold second k; ring,
      show second (1-p) (2*u) (2*v) = v*(1-u+u*k) by unfold second k; ring,
      negMulLog_mul v,negMulLog_mul v,delta,delta]
    ring
  rw [joint,joint,h,binEntropy_one_sub,contrast]
  unfold k at a b
  linarith only [a,b]

private theorem delta_deriv {a u k : ℝ} (ha : 0 < a) (hu : u ∈ Icc 0 a)
    (hk : k ∈ Ioo (0 : ℝ) 1) :
    0 < a^2-u^2*k^2 ∧
      HasDerivAt (delta a u) (u * (2 + log (a^2-u^2*k^2))) k := by
  have x : 0 < a-u*k := sub_pos.mpr
    ((mul_le_mul_of_nonneg_right hu.2 hk.1.le).trans_lt (mul_lt_of_lt_one_right ha hk.2))
  have y : 0 < a+u*k := add_pos_of_pos_of_nonneg ha (mul_nonneg hu.1 hk.1.le)
  have h := (hasDerivAt_id' k).const_mul u
  rw [show a^2-u^2*k^2 = (a-u*k)*(a+u*k) by ring,log_mul x.ne' y.ne']
  refine ⟨mul_pos x y,?_⟩
  apply (((hasDerivAt_negMulLog x.ne').comp k (h.const_sub a)).sub
    ((hasDerivAt_negMulLog y.ne').comp k (h.const_add a))).congr_deriv
  ring

private theorem contrast_strict {u v : ℝ} (hu : u ∈ Ioo (0 : ℝ) (1 / 2))
    (hv : v ∈ Ioo (0 : ℝ) (1 / 2)) :
    StrictAntiOn (contrast u v) (Ico 0 1) := by
  refine strictAntiOn_of_deriv_neg (convex_Ico _ _) ?_ ?_
  · unfold contrast delta
    fun_prop
  rw [interior_Ico]
  intro k hk
  let a := 1-u
  let b := 1-v
  have a1 : u < a := by unfold a; linarith [hu.2]
  have b1 : v < b := by unfold b; linarith [hv.2]
  have ap := hu.1.trans a1
  have bp := hv.1.trans b1
  obtain ⟨h₀,d₀⟩ := delta_deriv zero_lt_one ⟨zero_le_one,le_refl (1 : ℝ)⟩ hk
  obtain ⟨h₁,d₁⟩ := delta_deriv ap ⟨hu.1.le,a1.le⟩ hk
  obtain ⟨h₂,d₂⟩ := delta_deriv bp ⟨hv.1.le,b1.le⟩ hk
  obtain ⟨h₃,d₃⟩ := delta_deriv (mul_pos ap bp)
    ⟨mul_nonneg hu.1.le hv.1.le, mul_le_mul a1.le b1.le hv.1.le ap.le⟩ hk
  have ineq := mul_pos (sq_pos_of_pos hk.1) (mul_pos
    (sub_pos.mpr (pow_lt_pow_left₀ a1 hu.1.le two_ne_zero))
    (sub_pos.mpr (pow_lt_pow_left₀ b1 hv.1.le two_ne_zero)))
  have h := log_lt_log (mul_pos h₀ h₃) (show _ < (a^2-u^2*k^2)*(b^2-v^2*k^2) by
    linarith only [ineq])
  rw [log_mul h₀.ne' h₃.ne',log_mul h₁.ne' h₂.ne'] at h
  have d := ((((d₀.const_mul (u*v)).sub (d₁.const_mul v)).sub (d₂.const_mul u)).add d₃)
  have eq : deriv (contrast u v) k = _ := d.deriv
  rw [eq]
  linarith only [mul_lt_mul_of_pos_left h (mul_pos hu.1 hv.1)]

variable (n : Noise) {q r : ℝ}

/-- Targeting opposite bits is strictly more expensive on the joint
block when both marks have nontrivial probabilities. -/
theorem joint_lt_opposite (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    joint n.p q r < joint (1-n.p) q r := by
  have k : 1-2*n.p ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [n.small], by linarith [n.pos]⟩
  have a := contrast_strict (show q/2 ∈ Ioo (0 : ℝ) (1/2) from
    ⟨half_pos hq.1,by linarith [hq.2]⟩)
    (show r/2 ∈ Ioo (0 : ℝ) (1/2) from ⟨half_pos hr.1,by linarith [hr.2]⟩)
    (left_mem_Ico.mpr zero_lt_one) (Ioo_subset_Ico_self k) k.1
  rw [show contrast (q/2) (r/2) 0 = 0 by simp [contrast,delta], ← contrast_eq,
    mul_div_cancel₀ _ two_ne_zero,mul_div_cancel₀ _ two_ne_zero] at a
  exact sub_neg.mp a

theorem joint_le_opposite (hq : q ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1) :
    joint n.p q r ≤ joint (1-n.p) q r := by
  rcases hq.2.eq_or_lt with eq | q1
  · rw [eq,joint_one,joint_one]
  rcases hr.2.eq_or_lt with eq | r1
  · rw [eq,joint_swap,joint_one,joint_swap,joint_one]
  rcases hq.1.eq_or_lt with eq | q0
  · rw [← eq, joint_swap,joint_swap (1-n.p)]
    simp [joint,side,left,entropy,second,add_comm]
  rcases hr.1.eq_or_lt with eq | r0
  · rw [← eq]
    simp [joint,side,left,entropy,second,add_comm]
  exact (joint_lt_opposite n ⟨q0,q1⟩ ⟨r0,r1⟩).le

theorem left_le_opposite (hq : 0 ≤ q) (hr : r ∈ Icc (0 : ℝ) 1) :
    left n.p q r ≤ left (1-n.p) q r := by
  have lo := mul_le_mul_of_nonneg_right (show n.p ≤ 1-n.p by linarith [n.small]) hr.1
  have hi : (1-n.p)*r ≤ 1-n.p*r := by linarith [hr.2]
  have pos := mul_nonneg n.pos.le hr.1
  have e : binEntropy (n.p*r) ≤ binEntropy ((1-n.p)*r) := by
    rcases le_total ((1-n.p)*r) (1 / 2) with h | h
    · exact binEntropy_strictMonoOn.monotoneOn ⟨pos, by linarith⟩
        ⟨pos.trans lo, by linarith⟩ lo
    · rw [← binEntropy_one_sub ((1-n.p)*r)]
      exact binEntropy_strictMonoOn.monotoneOn ⟨pos, by linarith⟩
        ⟨by linarith, by linarith⟩ (by linarith)
  rw [left,left,sub_sub_cancel]
  linarith only [mul_le_mul_of_nonneg_left e hq]

end Rati.Condensation.NoisyParity.Masks.Priority
