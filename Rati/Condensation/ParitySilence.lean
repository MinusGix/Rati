/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityPriority

/-!
# Only the silent outcome contributes to the joint cost

A priority announcement pins one parity. On silence, the two by two parity
table has its positive row and column scaled by the two miss probabilities.
The remaining joint cost is exactly its unnormalized mutual information.
It decreases strictly as either mark grows while the other is below one.
A certain mark leaves zero joint cost.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

/-- Entropy of two masses, multiplied by their sum. -/
def pairEntropy (a b : ℝ) := negMulLog a + negMulLog b - negMulLog (a+b)

theorem scale_pair (a b t : ℝ) :
    pairEntropy (t*a) (t*b) = t * pairEntropy a b := by
  rw [pairEntropy, pairEntropy, ← mul_add]
  simp only [negMulLog_mul]
  ring

theorem pair_eq {a b : ℝ} (pos : 0 < a + b) :
    pairEntropy a b = (a+b) * binEntropy (a/(a+b)) := by
  have eq := scale_pair (a/(a+b)) (1-a/(a+b)) (a+b)
  rw [mul_div_cancel₀ _ pos.ne', mul_sub, mul_one, mul_div_cancel₀ _ pos.ne',
    add_sub_cancel_left] at eq
  simpa [pairEntropy, binEntropy_eq_negMulLog_add_negMulLog_one_sub] using eq

/-- Mixing different row proportions strictly increases entropy. -/
private theorem pair_lt {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (det : c * b < a * d) : pairEntropy a b + pairEntropy c d < pairEntropy (a+c) (b+d) := by
  let u := a+b
  let v := c+d
  have hu : 0 < u := add_pos ha hb
  have hv : 0 < v := add_pos hc hd
  have m := add_pos hu hv
  have neq : a/u ≠ c/v := ((div_lt_div_iff₀ hv hu).mpr (by unfold u v; linarith)).ne'
  have step := strictConcave_binEntropy.2
    (show a/u ∈ Icc (0 : ℝ) 1 from
      ⟨by positivity, (div_le_one hu).mpr (le_add_of_nonneg_right hb.le)⟩)
    (show c/v ∈ Icc (0 : ℝ) 1 from
      ⟨by positivity, (div_le_one hv).mpr (le_add_of_nonneg_right hd.le)⟩)
    neq (div_pos hu m) (div_pos hv m) (by rw [← add_div, div_self m.ne'])
  simp only [smul_eq_mul] at step
  rw [show u/(u+v)*(a/u) + v/(u+v)*(c/v) = (a+c)/(u+v) by
    field_simp] at step
  have res := mul_lt_mul_of_pos_left step m
  rw [mul_add, ← mul_assoc, mul_div_cancel₀ _ m.ne', ← mul_assoc, mul_div_cancel₀ _ m.ne'] at res
  rw [pair_eq hu, pair_eq hv, pair_eq (by linarith : 0 < a+c+(b+d)),
    show a+c+(b+d) = u+v by unfold u v; ring]
  exact res

/-- The Jensen gap of the two rows. Scaling the second row up increases
the gap when the determinant is positive. -/
def rowGap (a b c d t : ℝ) :=
  pairEntropy (a+t*c) (b+t*d) - pairEntropy a b - t * pairEntropy c d

private theorem rowGap_strict {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d)
    (det : c * b < a * d) : StrictMonoOn (rowGap a b c d) (Ici 0) := by
  intro s hs t _ st
  have pos := sub_pos.mpr st
  have h := pair_lt (add_pos_of_pos_of_nonneg ha (mul_nonneg hs hc.le))
    (add_pos_of_pos_of_nonneg hb (mul_nonneg hs hd.le)) (mul_pos pos hc) (mul_pos pos hd)
    (by linarith only [mul_lt_mul_of_pos_left det pos])
  rw [scale_pair, show a+s*c+(t-s)*c = a+t*c by ring,
    show b+s*d+(t-s)*d = b+t*d by ring] at h
  unfold rowGap
  linarith

private theorem half (z : ℝ) : negMulLog (z / 2) = (negMulLog z + z * log 2) / 2 := by
  rw [div_eq_mul_inv, negMulLog_mul, show negMulLog 2⁻¹ = log 2 / 2 by
    rw [negMulLog, log_inv]; ring]
  ring

/-- Unnormalized information in the silent table, using twice its
probabilities to remove the common factor one half. -/
theorem joint_silence (p q r : ℝ) :
    2 * joint p q r = rowGap (1-p) (p*(1-r)) p ((1-p)*(1-r)) (1-q) := by
  unfold rowGap pairEntropy joint entropy side left second
  rw [show 1 - p + (1-q)*p = 1-p*q by ring,
    show p*(1-r)+(1-q)*((1-p)*(1-r)) = (1-(1-p)*q)*(1-r) by ring,
    show 1-p*q+(1-(1-p)*q)*(1-r) = 2-q-(1-(1-p)*q)*r by ring,
    show 1-p+p*(1-r) = 1-p*r by ring, show p+(1-p)*(1-r) = 1-(1-p)*r by ring,
    show 1-q/2-(1-(1-p)*q)*r/2 = (2-q-(1-(1-p)*q)*r)/2 by ring]
  simp only [half, binEntropy_eq_negMulLog_add_negMulLog_one_sub, negMulLog_mul]
  ring

theorem joint_swap (p q r : ℝ) : joint p q r = joint p r q := by
  have h : rowGap (1-p) (p*(1-r)) p ((1-p)*(1-r)) (1-q) =
      rowGap (1-p) (p*(1-q)) p ((1-p)*(1-q)) (1-r) := by
    unfold rowGap pairEntropy
    rw [show 1-p+(1-q)*p = 1-p*q by ring, show 1-p+(1-r)*p = 1-p*r by ring,
      show p*(1-r)+(1-q)*((1-p)*(1-r)) = (1-(1-p)*q)*(1-r) by ring,
      show p*(1-q)+(1-r)*((1-p)*(1-q)) = (1-(1-p)*r)*(1-q) by ring,
      show 1-p*q+(1-(1-p)*q)*(1-r) = 1-p*r+(1-(1-p)*r)*(1-q) by ring,
      show 1-p+p*(1-r) = 1-p*r by ring, show 1-p+p*(1-q) = 1-p*q by ring,
      show p+(1-p)*(1-r) = 1-(1-p)*r by ring, show p+(1-p)*(1-q) = 1-(1-p)*q by ring]
    simp only [negMulLog_mul]
    ring
  linarith only [joint_silence p q r, joint_silence p r q, h]

theorem joint_one (p r : ℝ) : joint p 1 r = 0 := by
  have h := joint_silence p 1 r
  simp [rowGap] at h
  linarith

variable (n : Noise) {q r : ℝ}

theorem joint_strict_left (hr : r < 1) : StrictAntiOn (fun x => joint n.p x r) (Iic 1) := by
  intro a ha b hb lt
  have d : 0 < 1 - n.p := by linarith [n.small]
  have y := sub_pos.mpr hr
  have sa : (1 - a) ∈ Ici (0 : ℝ) := mem_Ici.mpr (sub_nonneg.mpr (mem_Iic.mp ha))
  have sb : (1 - b) ∈ Ici (0 : ℝ) := mem_Ici.mpr (sub_nonneg.mpr (mem_Iic.mp hb))
  have step := rowGap_strict d (mul_pos n.pos y) n.pos (mul_pos d y)
    (by linarith only [mul_pos (show 0 < 1-2*n.p by linarith [n.small]) y])
    sb sa (by linarith)
  rw [← joint_silence, ← joint_silence] at step
  exact lt_of_mul_lt_mul_left step (by norm_num)

theorem joint_strict_right (hq : q < 1) : StrictAntiOn (joint n.p q) (Iic 1) := by
  intro a ha b hb lt
  rw [joint_swap n.p q b, joint_swap n.p q a]
  exact joint_strict_left n hq ha hb lt

private theorem pair_le {a b c d : ℝ} (ha : 0 < a) (hb : 0 < b) (hc : 0 < c) (hd : 0 < d) :
    pairEntropy a b + pairEntropy c d ≤ pairEntropy (a+c) (b+d) := by
  rcases lt_trichotomy (c*b) (a*d) with lt | eq | gt
  · exact (pair_lt ha hb hc hd lt).le
  · have u := add_pos ha hb
    have v := add_pos hc hd
    have m : 0 < a+c+(b+d) := by positivity
    have h : a/(a+b) = c/(c+d) := (div_eq_div_iff u.ne' v.ne').mpr (by linarith)
    have k : (a+c)/(a+c+(b+d)) = c/(c+d) := (div_eq_div_iff m.ne' v.ne').mpr (by linarith)
    rw [pair_eq u, pair_eq v, pair_eq m, h, k]
    exact le_of_eq (by ring)
  · simpa only [add_comm (pairEntropy c d), add_comm c a, add_comm d b] using
      (pair_lt hc hd ha hb gt).le

/-- Homogeneous binary entropy is superadditive, including zero masses. -/
theorem pair_add_le {a b c d : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    pairEntropy a b + pairEntropy c d ≤ pairEntropy (a+c) (b+d) := by
  have closed : IsClosed {t : ℝ | pairEntropy (a+t) (b+t) + pairEntropy (c+t) (d+t) ≤
      pairEntropy (a+t+(c+t)) (b+t+(d+t))} := by
    unfold pairEntropy
    exact isClosed_le (by fun_prop) (by fun_prop)
  have sub := closure_minimal (s := Ioi (0 : ℝ)) (t := _)
    (fun t (ht : 0 < t) => pair_le (by positivity : 0 < a+t) (by positivity : 0 < b+t)
      (by positivity : 0 < c+t) (by positivity : 0 < d+t)) closed
  rw [closure_Ioi] at sub
  have step := sub (mem_Ici.mpr (le_refl (0 : ℝ)))
  simp only [mem_ofPred_eq,add_zero] at step
  exact step

/-- The silent-table formula makes the joint cost separately concave.
The homogeneous entropy of the sum of the rows is concave and the
subtracted row terms are affine. -/
theorem joint_concave_left (hr : r < 1) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun x => joint n.p x r) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy u v hu hv sum
  simp only [smul_eq_mul]
  rcases hu.eq_or_lt with zero | up
  · simp [← zero,show v = 1 by linarith]
  rcases hv.eq_or_lt with zero | vp
  · simp [← zero,show u = 1 by linarith]
  let a := 1-n.p
  let b := n.p*(1-r)
  let c := n.p
  let d := (1-n.p)*(1-r)
  have ha : 0 < a := by unfold a; linarith [n.small]
  have hc : 0 < c := n.pos
  have hb : 0 < b := mul_pos n.pos (sub_pos.mpr hr)
  have hd : 0 < d := mul_pos ha (sub_pos.mpr hr)
  have sx := sub_pos.mpr hx.2
  have sy := sub_pos.mpr hy.2
  have step := pair_le
    (show 0 < u * (a+(1-x)*c) by positivity) (show 0 < u * (b+(1-x)*d) by positivity)
    (show 0 < v * (a+(1-y)*c) by positivity) (show 0 < v * (b+(1-y)*d) by positivity)
  have combine (m k : ℝ) : u * (m+(1-x)*k) + v * (m+(1-y)*k) =
      m + (1-(u*x+v*y))*k := by linear_combination (m+k)*sum
  rw [scale_pair,scale_pair,combine,combine] at step
  have gap (z : ℝ) : 2 * joint n.p z r =
      pairEntropy (a+(1-z)*c) (b+(1-z)*d) - pairEntropy a b - (1-z)*pairEntropy c d :=
    joint_silence _ _ _
  linarith only [step,gap (u*x+v*y),congrArg (u * ·) (gap x),congrArg (v * ·) (gap y),
    congrArg (· * pairEntropy a b) sum,congrArg (· * pairEntropy c d) sum]

theorem joint_concave_right (hq : q < 1) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (joint n.p q) := by
  have eq : joint n.p q = fun x => joint n.p x q := funext (joint_swap _ _)
  rw [eq]
  exact joint_concave_left n hq

end Rati.Condensation.NoisyParity.Masks.Priority
