/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityGainBounds

/-!
# Increasing returns to simultaneous flag spending
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Double
open Real Set TwoReader Masks Rati.Learning

open Priority Weak
variable (n : Noise) {x r : ℝ}

private theorem diagonal {f : ℝ → ℝ → ℝ} {a b : ℝ}
    (d : DifferentiableAt ℝ (fun w : ℝ × ℝ => f w.1 w.2) (x,x))
    (l : HasDerivAt (fun t => f t x) a x) (h : HasDerivAt (f x) b x) :
    HasDerivAt (fun t => f t t) (a+b) x := by
  let L := fderiv ℝ (fun w : ℝ × ℝ => f w.1 w.2) (x,x)
  have m : HasFDerivAt (fun w : ℝ × ℝ => f w.1 w.2) L (x,x) := d.hasFDerivAt
  have t := hasDerivAt_id' x
  have c := hasDerivAt_const x x
  have l' : HasDerivAt (fun y => (y,x)) (1,0) x :=
    by simpa using (t.hasFDerivAt.prodMk c.hasFDerivAt).hasDerivAt
  have r' : HasDerivAt (fun y => (x,y)) (0,1) x :=
    by simpa using (c.hasFDerivAt.prodMk t.hasFDerivAt).hasDerivAt
  have u : HasDerivAt (fun y => (y,y)) (1,1) x :=
    by simpa using (t.hasFDerivAt.prodMk t.hasFDerivAt).hasDerivAt
  have la : a = L (1,0) := l.unique
    (m.comp_hasDerivAt (f := fun y => (y,x)) x l')
  have lb : b = L (0,1) := h.unique
    (m.comp_hasDerivAt (f := fun y => (x,y)) x r')
  rw [la,lb,← map_add,show ((1,0) : ℝ × ℝ) + (0,1) = (1,1) by ext <;> norm_num]
  exact m.comp_hasDerivAt (f := fun y => (y,y)) x u

private theorem marginal_diff (h : x ∈ Icc (0 : ℝ) (1 / 4)) :
    DifferentiableAt ℝ (fun w : ℝ × ℝ => marginalGain n w.1 w.2) (x,x) := by
  have p := (miss_pos n h).ne'
  have l := (miss_low n h).ne'
  have q := (quiet_pos n h h).ne'
  unfold quiet at q
  unfold marginalGain quiet
  fun_prop (disch := assumption)

private theorem marginal_up (c : corr n ≤ 0.7) (hx : x ∈ Icc (0 : ℝ) 0.15) :
    ∃ d, HasDerivAt (fun t => marginalGain n t t) d x ∧ 0 ≤ d := by
  have h : x ∈ Icc (0 : ℝ) (1 / 4) := ⟨hx.1,by linarith only [hx.2]⟩
  obtain ⟨d,l,_,b⟩ := marginal_left_bound n h h
  refine ⟨_,diagonal (marginal_diff n h) l (marginal_right n h h),?_⟩
  have q := quiet_pos n h h
  have p := miss_pos n h
  have a := miss_low n h
  have cmp : 1-(1-corr n)*x ≤ 2*(1-2*x)*(1-(1+corr n)*x) := by
    have lo : 0.745 ≤ 1-(1+corr n)*x := by
      linarith only [hx.2,mul_le_mul_of_nonneg_right c hx.1]
    have left := mul_nonneg (sub_nonneg.mpr (corr_lt n).le) hx.1
    linarith only [left,mul_le_mul (show (0.7 : ℝ) ≤ 1-2*x by linarith only [hx.2]) lo
      (by norm_num) (by linarith only [hx.2] : 0 ≤ 1-2*x)]
  rw [← neg_le_iff_add_nonneg,← neg_div,div_le_iff₀ (by positivity)]
  apply le_of_mul_le_mul_left _ (show 0 < 2*(1-(1+corr n)*x) by positivity)
  linarith only [mul_le_mul_of_nonneg_right b a.le,
    mul_le_mul_of_nonneg_left cmp (sq_nonneg (corr n))]

/-- Increasing both equal flag probabilities makes the next unit
of either flag at least as valuable. -/
theorem marginal_increases (c : corr n ≤ 0.7) :
    MonotoneOn (fun t => marginalGain n t t) (Icc (0 : ℝ) 0.15) := by
  intro a ha b hb le
  exact increasing (f := fun t => marginalGain n t t) le fun x h =>
    marginal_up n c ⟨ha.1.trans h.1,h.2.trans hb.2⟩

private theorem joint_diff (h : x ∈ Ioc (0 : ℝ) (1 / 4)) :
    DifferentiableAt ℝ (fun w : ℝ × ℝ => joint n.p (2*w.1) (2*w.2)) (x,x) := by
  have u : x ∈ Icc (0 : ℝ) (1 / 4) := ⟨h.1.le,h.2⟩
  have a := mul_pos n.pos (show 0 < 2*x by linarith [h.1])
  have b := mul_pos (show 0 < 1-n.p by linarith [n.small]) (show 0 < 2*x by linarith [h.1])
  have p := differentiableAt_binEntropy a.ne'
    (show n.p*(2*x) < 1 by linarith only [a,b,h.2]).ne
  have q := differentiableAt_binEntropy b.ne'
    (show (1-n.p)*(2*x) < 1 by linarith only [a,b,h.2]).ne
  have t := differentiableAt_negMulLog (show 0 < 2*x/2 by linarith only [h.1]).ne'
  have s : second n.p (2*x) (2*x) = (1-(1+corr n)*x)*x := by
    unfold second corr
    ring
  have v := differentiableAt_negMulLog (s.trans_gt (mul_pos (miss_pos n u) h.1)).ne'
  have z := differentiableAt_negMulLog
    (show 0 < 1-2*x/2-second n.p (2*x) (2*x) by
      rw [s, mul_div_cancel_left₀ _ two_ne_zero]
      exact quiet_pos n u u).ne'
  unfold joint Priority.left side Priority.entropy
  unfold second at v z ⊢
  fun_prop (disch := assumption)

private theorem joint_deriv (h : x ∈ Ioc (0 : ℝ) (1 / 4)) :
    HasDerivAt (fun t => joint n.p (2*t) (2*t)) (-(marginalGain n x x) + -marginalGain n x x)
      x := by
  have unit : 2*x ∈ Ioo (0 : ℝ) 1 := by constructor <;> linarith [h.1,h.2]
  have a := (weighted_deriv_right n (α := 0) (β := 0) unit unit).comp x
    ((hasDerivAt_id' x).const_mul 2)
  have d : HasDerivAt (fun y => joint n.p (2*x) (2*y)) (-marginalGain n x x) x := by
    rw [marginal_eq n h h,neg_neg]
    simpa only [Function.comp_def,weighted,zero_mul,add_zero,mul_one,
      div_mul_cancel₀ _ (two_ne_zero : (2 : ℝ) ≠ 0)] using a
  refine diagonal (f := fun s t => joint n.p (2*s) (2*t)) (joint_diff n h) ?_ d
  rw [show (fun y => joint n.p (2*y) (2*x)) = (fun y => joint n.p (2*x) (2*y)) by
    funext y; exact joint_swap _ _ _]
  exact d

private theorem joint_step {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0.15) (lt : a < b) :
    ∃ z ∈ Ioo a b, joint n.p (2*a) (2*a) - joint n.p (2*b) (2*b) =
      2 * marginalGain n z z * (b-a) := by
  let f (x : ℝ) := joint n.p (2*x) (2*x)
  have c : Continuous f := by
    unfold f joint Priority.left side Priority.entropy second
    fun_prop
  obtain ⟨z,hz,e⟩ := exists_hasDerivAt_eq_slope f
    (fun x => -marginalGain n x x + -marginalGain n x x) lt c.continuousOn
    (fun x hx => joint_deriv n ⟨ha.trans_lt hx.1,by linarith only [hx.2,hb]⟩)
  refine ⟨z,hz,?_⟩
  unfold f at e
  linarith only [(eq_div_iff (sub_pos.mpr lt).ne').mp e]

/-- For small marks, running the flags at double intensity on
one pair and staying silent on the other costs at most as much
jointly as spreading the announcements evenly. -/
theorem joint_double (c : corr n ≤ 0.7) (hr : r ∈ Ioc (0 : ℝ) 0.15) :
    information n + joint n.p (2*r) (2*r) ≤ 2 * joint n.p r r := by
  have h : 0 < r/2 := half_pos hr.1
  have b : r/2 < r := by linarith only [h]
  obtain ⟨x,hx,ex⟩ := joint_step n le_rfl (b.le.trans hr.2) h
  obtain ⟨y,hy,ey⟩ := joint_step n h.le hr.2 b
  have d := marginal_increases n c ⟨hx.1.le,(hx.2.trans b).le.trans hr.2⟩
    ⟨h.le.trans hy.1.le,hy.2.le.trans hr.2⟩ (hx.2.trans hy.1).le
  have z : joint n.p 0 0 = information n := by
    simp [joint,Priority.left,side,Priority.entropy,second,information]
  rw [mul_zero,z,mul_div_cancel₀ _ two_ne_zero] at ex
  rw [mul_div_cancel₀ _ two_ne_zero] at ey
  linarith only [ex,ey,mul_le_mul_of_nonneg_right d hr.1.le]

end Rati.Condensation.NoisyParity.Words.Double
