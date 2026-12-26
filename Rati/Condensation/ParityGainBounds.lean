/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityMarginalGain

/-!
# Uniform bounds on the marginal gain of a flag

The two marginal derivatives have opposite signs. First use this
on a large square to bound the price of extra flag mass. On a small
square we also need to compare the two prices to one another.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak
open Real Set

variable {n : Noise} {u v x y s K : ℝ}

/-- Estimate the divergence without taking any derivatives of logs
near zero. -/
private theorem divergence (hv : 0 < v) (le : v ≤ u) :
    let d := u * log (v/u) + u - v
    d ≤ 0 ∧ -(u-v)^2 ≤ 2*v*d := by
  have hu := hv.trans_le le
  constructor
  · have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos hv hu)) hu.le
    rw [mul_sub,mul_div_cancel₀ _ hu.ne'] at t
    linarith only [t]
  let f (z : ℝ) := (z-v)^2 + 2*v*(z*(log v-log z) + z-v)
  have a : f v ≤ f u := by
    apply increasing le
    intro z hz
    have p := hv.trans_le hz.1
    have d := hasDerivAt_id' z
    have b := (d.sub_const v).pow 2
    have c := (((d.mul ((d.log p.ne').const_sub (log v))).add d).sub_const v).const_mul (2*v)
    refine ⟨_,b.add c,?_⟩
    have t := mul_le_mul_of_nonneg_left (log_le_sub_one_of_pos (div_pos p hv)) hv.le
    rw [log_div p.ne' hv.ne',mul_sub v (z/v),mul_div_cancel₀ _ hv.ne'] at t
    norm_num
    linarith only [t,mul_inv_cancel₀ p.ne',congrArg (v * ·) (mul_inv_cancel₀ p.ne')]
  unfold f at a
  rw [log_div hv.ne' hu.ne']
  linarith only [a]

/-- Variation in one flag bounds the negative mixed derivative of the gain. -/
theorem marginal_left_bound (n : Noise) (hx : x ∈ Icc (0 : ℝ) (1 / 4))
    (hy : y ∈ Icc (0 : ℝ) (1 / 4)) :
    ∃ d, HasDerivAt (fun z => marginalGain n z y) d x ∧ d ≤ 0 ∧
      -(corr n ^ 2) ≤ 2 * quiet n x y * (1-(1+corr n)*x) * (1-(1+corr n)*y) * d := by
  let b := 1+corr n
  let w := (1-b*x)*(1-b*y) / quiet n x y
  have p := quiet_pos n hx hy
  have e : w * quiet n x y = (1-b*x)*(1-b*y) := div_mul_cancel₀ _ p.ne'
  have g : (b-w) * quiet n x y = corr n := by
    rw [sub_mul,e]
    unfold quiet b
    ring
  have le : w ≤ b := sub_nonneg.mp (nonneg_of_mul_nonneg_left
    (g.trans_ge (corr_pos n).le) p)
  have l : 0 < w := div_pos (mul_pos (miss_pos n hx) (miss_pos n hy)) p
  obtain ⟨a,t⟩ := divergence l le
  refine ⟨_,marginal_left n hx hy,a,?_⟩
  let d := b * log (w/b) + b - w
  change _ ≤ 2 * quiet n x y * (1-b*x) * (1-b*y) * d
  have h : -(b-w)^2 ≤ 2*w*d := t
  rw [← g, mul_pow]
  linarith only [mul_le_mul_of_nonneg_right h (sq_nonneg (quiet n x y)),
    congrArg (fun z => z * quiet n x y * d) e]

private theorem right_control (n : Noise) (hx : x ∈ Icc (0 : ℝ) (1 / 4))
    (hy : y ∈ Icc (0 : ℝ) s) (hs : s ≤ 1 / 4) :
    ∃ d, HasDerivAt (marginalGain n x) d y ∧ 0 ≤ d ∧
      (1-2*s)*(1-s)*d ≤ 2 * information n := by
  have yq : y ∈ Icc (0 : ℝ) (1 / 4) := ⟨hy.1,hy.2.trans hs⟩
  have t := quiet_pos n hx yq
  have l := miss_low n yq
  have u := miss_pos n yq
  have a : 1-2*s ≤ (1-(1-corr n)*y)*(1-(1+corr n)*y) := by
    linarith only [hy.2,mul_nonneg (mul_nonneg (sub_pos.mpr (corr_lt n)).le hy.1)
      (mul_nonneg (add_pos zero_lt_one (corr_pos n)).le hy.1)]
  have z : 0 ≤ 1-2*x := by linarith [hx.2]
  have b : (1-2*x)*(1-s) ≤ quiet n x y := by
    unfold quiet
    linarith only [hx.1,mul_le_mul_of_nonneg_left hy.2 z,
      mul_nonneg hx.1 (sub_nonneg.mpr yq.2),
      mul_nonneg (mul_nonneg (corr_pos n).le hx.1) hy.1]
  have w := mul_pos (mul_pos l u) t
  have f := mul_le_mul a b (mul_nonneg z (by linarith)) (mul_pos l u).le
  refine ⟨_,marginal_right n hx yq,div_nonneg (mul_nonneg (sq_nonneg _) z) w.le,?_⟩
  rw [← mul_div_assoc,div_le_iff₀ w]
  linarith only [mul_le_mul_of_nonneg_left f (sq_nonneg (corr n)),
    mul_le_mul_of_nonneg_right (info_lower n) w.le]

theorem gain_cap (n : Noise) (hx : x ∈ Icc (0 : ℝ) (1 / 4))
    (hy : y ∈ Icc (0 : ℝ) s) (hs : s ≤ 1 / 4)
    (bound : 2 * s ≤ (K - 1) * (1 - 2 * s) * (1 - s)) : marginalGain n x y ≤ K * information n := by
  have yq : y ∈ Icc (0 : ℝ) (1 / 4) := ⟨hy.1,hy.2.trans hs⟩
  have a : -marginalGain n 0 y ≤ -marginalGain n x y := by
    apply increasing (f := fun z => -marginalGain n z y) hx.1
    intro z hz
    obtain ⟨d,h,lo,_⟩ := marginal_left_bound n ⟨hz.1,hz.2.trans hx.2⟩ yq
    exact ⟨_,h.neg,neg_nonneg.mpr lo⟩
  let m := (1-2*s)*(1-s)
  have b : 2*information n*0 - m*marginalGain n 0 0 ≤
      2*information n*y - m*marginalGain n 0 y := by
    apply increasing (f := fun z => 2*information n*z - m*marginalGain n 0 z) hy.1
    intro z hz
    obtain ⟨d,h,_,le⟩ := right_control n (by norm_num : (0:ℝ) ∈ Icc (0:ℝ) (1/4))
      ⟨hz.1,hz.2.trans hy.2⟩ hs
    refine ⟨_,((hasDerivAt_id' z).const_mul (2*information n)).sub (h.const_mul m),?_⟩
    rw [mul_one]
    exact sub_nonneg.mpr le
  rw [marginal_origin] at b
  have p : 0 < m := mul_pos (by linarith) (by linarith)
  have i := (info_pos n).le
  apply le_of_mul_le_mul_left _ p
  unfold m at *
  linarith only [mul_le_mul_of_nonneg_left a p.le,b,
    mul_le_mul_of_nonneg_right bound i,mul_le_mul_of_nonneg_right hy.2 i]

private theorem chord {f : ℝ → ℝ} {a b l r : ℝ}
    (ha : a ∈ Icc (0 : ℝ) s) (hb : b ∈ Icc (0 : ℝ) s)
    (h : ∀ z ∈ Icc (0 : ℝ) s, ∃ d, HasDerivAt f d z ∧ d ∈ Icc l r) :
    ∃ d ∈ Icc l r, f b - f a = d * (b-a) := by
  have step {u v : ℝ} (l₁ : 0 ≤ u) (l₂ : v ≤ s) (lt : u < v) :
      ∃ d ∈ Icc l r, f v - f u = d * (v-u) := by
    have diff (z) (hz : z ∈ Icc u v) :=
      (h z ⟨l₁.trans hz.1,hz.2.trans l₂⟩).choose_spec.1.differentiableAt
    obtain ⟨z,hz,e⟩ := exists_deriv_eq_slope f lt
      (fun z hz => (diff z hz).continuousAt.continuousWithinAt)
      (fun z hz => (diff z (Ioo_subset_Icc_self hz)).differentiableWithinAt)
    obtain ⟨d,k,g⟩ := h z ⟨l₁.trans hz.1.le,hz.2.le.trans l₂⟩
    rw [k.deriv] at e
    exact ⟨d,g,((eq_div_iff (sub_pos.mpr lt).ne').mp e).symm⟩
  rcases lt_trichotomy a b with t | t | t
  · exact step ha.1 hb.2 t
  · obtain ⟨d,_,g⟩ := h a ha
    exact ⟨d,g,by rw [t]; ring⟩
  obtain ⟨d,m,e⟩ := step hb.1 ha.2 t
  exact ⟨d,m,by linarith only [e]⟩

private theorem gain_path (h : High n)
    (hx : x ∈ Icc (0 : ℝ) 0.02) (hy : y ∈ Icc (0 : ℝ) 0.02)
    (hu : u ∈ Icc (0 : ℝ) 0.02) (hv : v ∈ Icc (0 : ℝ) 0.02) :
    ∃ d ∈ Icc (-(1.2*information n)) 0, ∃ e ∈ Icc 0 (2.2*information n),
      marginalGain n x y - marginalGain n u v = d*(x-u) + e*(y-v) := by
  have q {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 0.02) : z ∈ Icc (0 : ℝ) (1 / 4) :=
    ⟨hz.1,hz.2.trans (by norm_num)⟩
  have b {z : ℝ} (hz : z ∈ Icc (0 : ℝ) 0.02) : 0.972 ≤ 1-(1+corr n)*z := by
    linarith only [hz.2,mul_le_mul_of_nonneg_right h.bound hz.1]
  have left (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 0.02) :
      ∃ d, HasDerivAt (fun t => marginalGain n t y) d z ∧
        d ∈ Icc (-(1.2*information n)) 0 := by
    obtain ⟨d,a,hi,e⟩ := marginal_left_bound n (q hz) (q hy)
    have t : 0.96 ≤ quiet n z y := by
      unfold quiet
      linarith only [hz.2,hy.2,mul_nonneg
        (mul_nonneg (add_pos zero_lt_one (corr_pos n)).le hz.1) hy.1]
    have c := mul_le_mul (mul_le_mul t (b hz) (by norm_num)
      (quiet_pos n (q hz) (q hy)).le) (b hy) (by norm_num)
      (mul_nonneg (quiet_pos n (q hz) (q hy)).le (miss_pos n (q hz)).le)
    refine ⟨d,a,?_,hi⟩
    linarith only [mul_le_mul_of_nonpos_right c hi,e,info_lower n,info_pos n]
  have right (z : ℝ) (hz : z ∈ Icc (0 : ℝ) 0.02) :
      ∃ d, HasDerivAt (marginalGain n u) d z ∧ d ∈ Icc 0 (2.2*information n) := by
    obtain ⟨d,a,lo,e⟩ := right_control n (q hu) hz (by norm_num)
    exact ⟨d,a,lo,by linarith only [e,lo]⟩
  obtain ⟨d,m,e⟩ := chord hu hx left
  obtain ⟨w,g,f⟩ := chord hv hy right
  exact ⟨d,m,w,g,by linarith only [e,f]⟩

theorem gain_floor (h : High n)
    (hx : x ∈ Icc (0 : ℝ) 0.02) (hy : y ∈ Icc (0 : ℝ) 0.02) :
    0.97 * information n ≤ marginalGain n x y := by
  have z : (0 : ℝ) ∈ Icc (0 : ℝ) 0.02 := by norm_num
  obtain ⟨d,m,w,g,e⟩ := gain_path h hx hy z z
  rw [marginal_origin] at e
  linarith only [e,mul_le_mul_of_nonneg_right m.1 hx.1,mul_nonneg g.1 hy.1,
    mul_le_mul_of_nonneg_left hx.2 (info_pos n).le,info_pos n]

theorem gain_diff (h : High n)
    (hx : x ∈ Icc (0 : ℝ) 0.02) (hy : y ∈ Icc (0 : ℝ) 0.02)
    (hu : u ∈ Icc (0 : ℝ) 0.02) (hv : v ∈ Icc (0 : ℝ) 0.02) :
    |marginalGain n x y - marginalGain n u v| ≤
      information n * (1.2 * |x-u| + 2.2 * |y-v|) := by
  obtain ⟨d,m,w,g,e⟩ := gain_path h hx hy hu hv
  rw [e]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonpos m.2,abs_of_nonneg g.1]
  linarith only [mul_le_mul_of_nonneg_right m.1 (abs_nonneg (x-u)),
    mul_le_mul_of_nonneg_right g.2 (abs_nonneg (y-v))]

end Rati.Condensation.NoisyParity.Masks.Weak
