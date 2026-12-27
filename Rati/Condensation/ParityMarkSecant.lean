/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySymmetricSecant

/-!
# Comparing two pairs of mark widths at fixed noise
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

variable {x y u v a b : ℝ}

/-- Lower bound the entropy slope by its derivative at the right
endpoint. The ratio bound is convenient with rational endpoints. -/
theorem entropy_step {k : ℝ} (pos : 0 < k) (l : 0 ≤ x) (h : x ≤ y)
    (r : k * y ≤ 1 - y) : log k * (y-x) ≤ binEntropy y - binEntropy x := by
  rcases h.eq_or_lt with rfl|lt
  · simp
  have p := l.trans_lt lt
  have q : y < 1 := by linarith only [r,mul_pos pos p]
  have c := strictConcave_binEntropy.concaveOn.le_slope_of_hasDerivAt
    ⟨l,lt.le.trans q.le⟩ ⟨p.le,q.le⟩ lt (hasDerivAt_binEntropy p.ne' q.ne)
  rw [slope_def_field,← log_div (sub_pos.mpr q).ne' p.ne'] at c
  exact (le_div_iff₀ (sub_pos.mpr lt)).mp ((log_le_log pos ((le_div_iff₀ p).mpr r)).trans c)

theorem scaled_step {k t : ℝ} (pos : 0 < k) (l : 0 ≤ x) (h : x ≤ y)
    (r : k * y ≤ 1 - y) (ht : t ∈ Icc (0 : ℝ) 1) :
    log k * (t*y-t*x) ≤ binEntropy (t*y) - binEntropy (t*x) := by
  have m := mul_le_of_le_one_left (l.trans h) ht.2
  exact entropy_step pos (mul_nonneg ht.1 l) (mul_le_mul_of_nonneg_left h ht.1)
    ((mul_le_mul_of_nonneg_left m pos.le).trans (r.trans (sub_le_sub_left m _)))

theorem side_step (n : Noise) {k : ℝ} (pos : 0 < k) (l : 0 ≤ x) (h : x ≤ y)
    (r : k * y ≤ 1 - y) :
    log k * (y-x) ≤ 2*(side n.p y - side n.p x) := by
  unfold side
  linarith only [scaled_step pos l h r (t := n.p) ⟨n.pos.le,by linarith only [n.small]⟩,
    scaled_step pos l h r (t := 1-n.p) ⟨by linarith only [n.small],sub_le_self _ n.pos.le⟩]

/-- The loss of residual dependence is controlled by the increase
as a fraction of the remaining width. This also covers decreasing
the mark, which can only increase residual dependence. -/
theorem retain (n : Noise) (i : x ∈ Ioo (0 : ℝ) 1) (j : y < 1) (k : u < 1)
    (p : 0 ≤ a) (m : u - x ≤ a * (1 - u)) :
    (1-a) * joint n.p x y ≤ joint n.p u y := by
  have g : 0 ≤ joint n.p x y := by
    have e := joint_anti n i.2.le le_rfl le_rfl j.le
    rwa [joint_one] at e
  rcases le_or_gt u x with t|t
  · exact (mul_le_of_le_one_left g (sub_le_self _ p)).trans (joint_anti n t i.2.le le_rfl j.le)
  have w := m.trans (mul_le_mul_of_nonneg_left (sub_le_sub_left t.le _) p)
  apply le_of_mul_le_mul_left _ (sub_pos.mpr i.2)
  linarith only [Diagonal.joint_line n i.1 t k j,mul_le_mul_of_nonneg_right w g]

/-- Move both marks. The loss fractions add because the product of
the two corrections is nonnegative. -/
theorem retain_both (n : Noise) (i : x ∈ Ioo (0 : ℝ) 1) (j : y ∈ Ioo (0 : ℝ) 1)
    (k : u < 1) (l : v < 1) (p : 0 ≤ a) (q : 0 ≤ b)
    (m : u - x ≤ a * (1 - u)) (s : v - y ≤ b * (1 - v)) :
    (1-a-b) * joint n.p x y ≤ joint n.p u v := by
  have g : 0 ≤ joint n.p x y := by
    have e := joint_anti n i.2.le le_rfl le_rfl j.2.le
    rwa [joint_one] at e
  rcases le_or_gt b 1 with h|h
  · have first := retain n i j.2 k p m
    have last := retain n j k l q s
    rw [joint_swap n.p y u,joint_swap n.p v u] at last
    linarith only [last,mul_le_mul_of_nonneg_left first (sub_nonneg.mpr h),
      mul_nonneg (mul_nonneg p q) g]
  have z := joint_anti n k.le le_rfl le_rfl l.le
  rw [joint_one] at z
  exact le_trans (mul_nonpos_of_nonpos_of_nonneg (by linarith only [h,p]) g) z

end Rati.Condensation.NoisyParity.Masks.Priority
