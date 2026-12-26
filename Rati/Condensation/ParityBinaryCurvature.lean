/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityJointVariation

/-!
# Concavity of the joint cost along the diagonal
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Rati.Learning

namespace Tangent
open Priority

variable {n : Noise} {x y z a b : ℝ}

private theorem diagonal {g : ℝ → ℝ → ℝ}
    (h : DifferentiableAt ℝ (fun z : ℝ × ℝ => g z.1 z.2) (x,x))
    (l : HasDerivAt (fun t => g t x) a x)
    (r : HasDerivAt (g x) b x) : HasDerivAt (fun t => g t t) (a+b) x := by
  have d := h.hasFDerivAt
  have k := hasDerivAt_const x x
  have i := hasDerivAt_id' x
  have pair {f g : ℝ → ℝ} {u v : ℝ} (hf : HasDerivAt f u x) (hg : HasDerivAt g v x) :
      HasDerivAt (fun t => (f t,g t)) (u,v) x :=
    HasFDerivAt.prodMk hf hg
  refine (d.comp_hasDerivAt (f := fun t => (t,t)) x (pair i i)).congr_deriv ?_
  have e := (d.comp_hasDerivAt (f := fun t => (t,x)) x (pair i k)).unique l
  have f := (d.comp_hasDerivAt (f := fun t => (x,t)) x (pair k i)).unique r
  rw [show ((1,1) : ℝ × ℝ) = (1,0) + (0,1) by simp,map_add,e,f]

private theorem gain_diff (n : Noise) (hx : x ∈ Icc (0 : ℝ) (1 / 4)) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => marginalGain n z.1 z.2) (x,x) := by
  have a := (miss_low n hx).ne'
  have b := (miss_pos n hx).ne'
  have c := (quiet_pos n hx hx).ne'
  unfold marginalGain
  unfold Weak.quiet at c ⊢
  fun_prop (disch := first | exact a | exact b | exact c)

/-- The increase when moving the flag itself dominates the decrease
caused by moving the other flag. -/
theorem gain_mono (n : Noise) : MonotoneOn (fun t => marginalGain n t t) (Icc 0 (1 / 8)) := by
  intro u hu v hv le
  apply increasing le
  intro t ht
  have h : t ∈ Icc (0:ℝ) (1/4) := ⟨hu.1.trans ht.1,ht.2.trans (hv.2.trans (by norm_num))⟩
  obtain ⟨d,l,_,k⟩ := marginal_left_bound n h h
  refine ⟨_,diagonal (gain_diff n h) l (marginal_right n h h),?_⟩
  let r := 1 - (1+corr n)*t
  let s := 1 - (1-corr n)*t
  let m := Weak.quiet n t t
  have a : 0 < r := miss_pos n h
  have b : 0 < s := miss_low n h
  have c : 0 < m := quiet_pos n h h
  have u1 : 3/4 ≤ 1 - 2*t := by linarith only [ht.2,hv.2]
  have u2 : 3/4 ≤ r := by
    unfold r
    linarith only [u1,mul_le_mul_of_nonneg_right (corr_lt n).le h.1]
  have w : s ≤ 2*(1-2*t)*r := by
    unfold s
    linarith only [mul_le_mul u1 u2 (by norm_num) (by linarith),
      mul_nonneg (sub_pos.mpr (corr_lt n)).le h.1]
  change 0 ≤ d + corr n ^ 2 * (1-2*t)/(s*r*m)
  rw [add_comm,← neg_le_iff_add_nonneg,le_div_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*r by positivity)
  change -(corr n ^ 2) ≤ 2*m*r*r*d at k
  linarith only [mul_le_mul_of_nonneg_right k b.le,
    mul_le_mul_of_nonneg_right w (sq_nonneg (corr n))]

private theorem joint_diff (n : Noise) (h : x ∈ Ioo (0 : ℝ) 1) :
    DifferentiableAt ℝ (fun z : ℝ × ℝ => joint n.p z.1 z.2) (x,x) := by
  have a := mul_pos n.pos h.1
  have b := mul_pos (sub_pos.mpr (by linarith [n.small] : n.p < 1)) h.1
  have c : n.p * x < 1 := by
    linarith only [n.small,mul_lt_mul_of_pos_left h.2 n.pos]
  have d : (1-n.p) * x < 1 := by linarith only [h.2,a]
  have e := half_pos (mul_pos (sub_pos.mpr d) h.1)
  have f : 0 < 1 - x/2 - (1 - (1-n.p)*x)*x/2 := by
    linarith only [h.2,mul_pos b h.1]
  simp only [joint,Priority.left,side,Priority.entropy,second,
    binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog]
  fun_prop (disch := first
    | exact a.ne'
    | exact b.ne'
    | exact (sub_pos.mpr c).ne'
    | exact (sub_pos.mpr d).ne'
    | exact (half_pos h.1).ne'
    | exact e.ne'
    | exact f.ne')

theorem joint_deriv (n : Noise) (h : x ∈ Ioc (0 : ℝ) (1 / 4)) :
    HasDerivAt (fun y => joint n.p (2*y) (2*y)) (-(2*marginalGain n x x)) x := by
  have m : 2*x ∈ Ioo (0:ℝ) 1 := by constructor <;> linarith [h.1,h.2]
  have r : HasDerivAt (joint n.p (2*x)) (-marginalGain n x x/2) (2*x) := by
    have a := weighted_deriv_right n (α := 0) (β := 0) m m
    rw [marginal_eq n h h,neg_neg]
    rw [show weighted n 0 0 (2*x) = joint n.p (2*x) by
      funext t; simp [weighted]] at a
    exact a
  have l : HasDerivAt (fun t => joint n.p t (2*x)) (-marginalGain n x x/2) (2*x) := by
    rw [show (fun t => joint n.p t (2*x)) = joint n.p (2*x) from
      funext (fun t => joint_swap _ _ _)]
    exact r
  have e := (diagonal (g := joint n.p) (joint_diff n m) l r).comp x
    ((hasDerivAt_id' x).const_mul 2)
  exact e.congr_deriv (by ring)

/-- The tangent to the diagonal joint curve is an upper bound.
The slope is minus twice the marginal gain. -/
theorem joint_upper (n : Noise) (hx : x ∈ Ioc (0 : ℝ) (1 / 8)) (hy : y ∈ Ioc (0 : ℝ) (1 / 8)) :
    joint n.p (2*y) (2*y) + 2 * marginalGain n x x * (y-x) ≤ joint n.p (2*x) (2*x) := by
  let f (t : ℝ) := joint n.p (2*t) (2*t) + 2 * marginalGain n x x * (t-x)
  have d (t : ℝ) (h : t ∈ Ioc (0:ℝ) (1/8)) :
      HasDerivAt f (-(2*marginalGain n t t) + 2*marginalGain n x x * 1) t :=
    (joint_deriv n ⟨h.1,h.2.trans (by norm_num)⟩).add
      (((hasDerivAt_id' t).sub_const x).const_mul _)
  suffices f y ≤ f x by simpa [f] using this
  rcases le_total y x with l|l
  · apply increasing l
    intro t ht
    have h : t ∈ Ioc (0:ℝ) (1/8) := ⟨hy.1.trans_le ht.1,ht.2.trans hx.2⟩
    refine ⟨_,d _ h,?_⟩
    linarith only [gain_mono n (Ioc_subset_Icc_self h) (Ioc_subset_Icc_self hx) ht.2]
  apply neg_le_neg_iff.mp
  apply increasing (f := fun t => -f t) l
  intro t ht
  have h : t ∈ Ioc (0:ℝ) (1/8) := ⟨hx.1.trans_le ht.1,ht.2.trans hy.2⟩
  refine ⟨_,(d _ h).neg,?_⟩
  linarith only [gain_mono n (Ioc_subset_Icc_self hx) (Ioc_subset_Icc_self h) ht.1]

end Tangent

end Rati.Condensation.NoisyParity.Masks.Binary
