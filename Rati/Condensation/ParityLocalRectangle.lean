/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityOrientation

/-!
# A rectangle of noisy reports

Keep fractions `a,b` of the two left bits and `c,d` of the two right bits.
The contribution of this rectangle to conditional mutual information is
separately concave in the two pairs. At fixed small rejection rates on
each side, its minimum comes from rejecting only on the same bit.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Local
open Real Set Priority

/-- Chance of a local event given the opposite bit. -/
def mix (p a b : ℝ) := (1-p)*a + p*b

/-- Mutual information in a rectangle, multiplied by its probability.
The expression stays defined when the rectangle is empty. -/
def rect (p a b c d : ℝ) :=
  (pairEntropy (c * mix p a b) (d * mix p b a) -
    a * pairEntropy ((1-p)*c) (p*d) - b * pairEntropy (p*c) ((1-p)*d)) / 2

variable (p a b c d : ℝ)

theorem mix_compl : mix p (1-a) (1-b) = 1 - mix p a b := by unfold mix; ring

theorem mix_flip : mix (1-p) a b = mix p b a := by unfold mix; ring

private theorem matrix :
    2 * rect p a b c d =
      let A := (1-p)*a*c
      let B := p*a*d
      let C := p*b*c
      let D := (1-p)*b*d
      pairEntropy (A+C) (B+D) - pairEntropy A B - pairEntropy C D := by
  dsimp only [rect,mix]
  rw [← scale_pair,← scale_pair,
    show c*((1-p)*a+p*b) = (1-p)*a*c+p*b*c by ring,
    show d*((1-p)*b+p*a) = p*a*d+(1-p)*b*d by ring,
    show a*((1-p)*c) = (1-p)*a*c by ring, show a*(p*d) = p*a*d by ring,
    show b*(p*c) = p*b*c by ring,show b*((1-p)*d) = (1-p)*b*d by ring]
  ring

theorem rect_swap : rect p a b c d = rect p c d a b := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [matrix,matrix]
  dsimp only
  rw [show (1-p)*c*a = (1-p)*a*c by ring,show p*c*b = p*b*c by ring,
    show p*d*a = p*a*d by ring,show (1-p)*d*b = (1-p)*b*d by ring]
  unfold pairEntropy
  rw [show (1-p)*a*c+p*b*c+(p*a*d+(1-p)*b*d) =
      (1-p)*a*c+p*a*d+(p*b*c+(1-p)*b*d) by ring]
  ring

theorem rect_flip : rect p b a c d = rect (1-p) a b c d := by
  rw [rect,rect,mix_flip,mix_flip,sub_sub_cancel]
  ring

theorem rect_joint : rect p 1 (1-a) 1 (1-b) = joint p a b := by
  apply mul_left_cancel₀ (two_ne_zero : (2 : ℝ) ≠ 0)
  rw [matrix,joint_silence]
  simp only [rowGap,mul_one, mul_comm p (1-a),
    show (1-p)*(1-a)*(1-b) = (1-a)*((1-p)*(1-b)) by ring,
    mul_assoc (1-a) p,scale_pair]

variable {a b c d} (n : Noise)

theorem rect_nonneg (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : 0 ≤ c) (hd : 0 ≤ d) :
    0 ≤ rect n.p a b c d := by
  have hp := n.pos
  have hk : 0 < 1-n.p := by linarith [n.small]
  have h := matrix n.p a b c d
  dsimp only at h
  linarith only [h, pair_add_le (by positivity : 0 ≤ (1-n.p)*a*c)
    (by positivity : 0 ≤ n.p*a*d) (by positivity : 0 ≤ n.p*b*c)
    (by positivity : 0 ≤ (1-n.p)*b*d)]

theorem rect_chord {x y u v : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hx : 0 ≤ x) (hy : 0 ≤ y)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u * rect n.p a b c d + v * rect n.p x y c d ≤
      rect n.p (u*a+v*x) (u*b+v*y) c d := by
  have hp := n.pos
  have hk : 0 < 1-n.p := by linarith [n.small]
  have nn {z w : ℝ} (hz : 0 ≤ z) (hw : 0 ≤ w) : 0 ≤ mix n.p z w :=
    add_nonneg (mul_nonneg hk.le hz) (mul_nonneg hp.le hw)
  have step := pair_add_le (mul_nonneg hu (mul_nonneg hc (nn ha hb)))
    (mul_nonneg hu (mul_nonneg hd (nn hb ha))) (mul_nonneg hv (mul_nonneg hc (nn hx hy)))
    (mul_nonneg hv (mul_nonneg hd (nn hy hx)))
  rw [scale_pair,scale_pair] at step
  have combine (i j k l z : ℝ) :
      z * mix n.p (u*i+v*k) (u*j+v*l) = u*(z*mix n.p i j)+v*(z*mix n.p k l) := by
    unfold mix
    ring
  unfold rect
  rw [combine,combine]
  linarith only [step]

private theorem rect_endpoints {z : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1) (hc : 0 ≤ c) (hd : 0 ≤ d)
    (lo : z ≤ rect n.p 1 (1 - (a + b)) c d) (hi : z ≤ rect n.p (1 - (a + b)) 1 c d) :
    z ≤ rect n.p (1-a) (1-b) c d := by
  rcases (add_nonneg ha hb).eq_or_lt with zero | pos
  · simpa [show a = 0 by linarith,show b = 0 by linarith] using lo
  let u := b/(a+b)
  let v := a/(a+b)
  have hu : 0 ≤ u := div_nonneg hb pos.le
  have hv : 0 ≤ v := div_nonneg ha pos.le
  have e : u+v = 1 := by unfold u v; rw [← add_div,add_comm,div_self pos.ne']
  have k := sub_nonneg.mpr hs
  have step := rect_chord n zero_le_one k k zero_le_one hc hd hu hv
  rw [show u*1+v*(1-(a+b)) = 1-a by unfold u v; field_simp; ring,
    show u*(1-(a+b))+v*1 = 1-b by unfold u v; field_simp; ring] at step
  have w := add_le_add (mul_le_mul_of_nonneg_left lo hu) (mul_le_mul_of_nonneg_left hi hv)
  rw [← add_mul,e,one_mul] at w
  exact w.trans step

/-- For given marginal removal rates at most one half, the least residual
information comes from removing exclusively from one common bit. -/
theorem rect_minimum (ha : 0 ≤ a) (hb : 0 ≤ b) (hs : a + b ≤ 1)
    (hc : 0 ≤ c) (hd : 0 ≤ d) (ht : c + d ≤ 1) :
    joint n.p (a+b) (c+d) ≤ rect n.p (1-a) (1-b) (1-c) (1-d) := by
  have opp := joint_le_opposite n ⟨add_nonneg ha hb,hs⟩ ⟨add_nonneg hc hd,ht⟩
  apply rect_endpoints n ha hb hs (by linarith) (by linarith)
  · rw [rect_swap]
    apply rect_endpoints n hc hd ht zero_le_one (sub_nonneg.mpr hs)
    · rw [rect_joint,joint_swap]
    · rw [rect_flip,rect_joint,joint_swap (1-n.p)]
      exact opp
  · rw [rect_swap]
    apply rect_endpoints n hc hd ht (sub_nonneg.mpr hs) zero_le_one
    · rw [rect_swap,rect_flip,rect_joint]
      exact opp
    · rw [rect_flip,rect_swap,rect_flip,sub_sub_cancel,rect_joint]

variable (a b c d)

/-- Probability of a rectangle of reports. -/
def mass (p a b c d : ℝ) := (a * mix p c d + b * mix p d c) / 2

theorem mass_swap : mass p a b c d = mass p c d a b := by unfold mass mix; ring

theorem mass_compl : mass p a b (1-c) (1-d) = (a+b)/2 - mass p a b c d := by
  rw [mass,mass,mix_compl,mix_compl]
  ring

theorem pair_unit (x : ℝ) : pairEntropy x (1-x) = binEntropy x := by
  simp [pairEntropy,binEntropy_eq_negMulLog_add_negMulLog_one_sub]

private theorem pair_split (x y : ℝ) :
    pairEntropy (c*x) (d*y) + pairEntropy ((1-c)*x) ((1-d)*y) =
      pairEntropy x y + x * binEntropy c + y * binEntropy d -
        pairEntropy (c*x+d*y) ((1-c)*x+(1-d)*y) := by
  unfold pairEntropy
  rw [show c*x+d*y+((1-c)*x+(1-d)*y) = x+y by ring]
  simp only [binEntropy_eq_negMulLog_add_negMulLog_one_sub,negMulLog_mul]
  ring

/-- A binary split of the right side. Its entropy given the left report
is added to the joint cost, and its entropy in the rectangle is subtracted. -/
theorem rect_split :
    rect p a b c d + rect p a b (1-c) (1-d) = rect p a b 1 1 +
      (a * binEntropy (mix p c d) + b * binEntropy (mix p d c)) / 2 -
        pairEntropy (mass p a b c d) (mass p a b (1-c) (1-d)) := by
  have first := pair_split c d (mix p a b) (mix p b a)
  have second := pair_split c d (1-p) p
  have third := pair_split c d p (1-p)
  have e : pairEntropy (c * mix p a b + d * mix p b a)
        ((1-c)*mix p a b + (1-d)*mix p b a) =
      2 * pairEntropy (mass p a b c d) (mass p a b (1-c) (1-d)) := by
    rw [mass_swap,mass_swap p a b (1-c),← scale_pair,mass,mass,
      mul_div_cancel₀ _ two_ne_zero,mul_div_cancel₀ _ two_ne_zero]
  rw [e] at first
  rw [mul_comm c (1-p),mul_comm d p,mul_comm (1-c) (1-p),mul_comm (1-d) p,
    ← mix,← mix,mix_compl,pair_unit] at second
  rw [mul_comm c p,mul_comm d (1-p),mul_comm (1-c) p,mul_comm (1-d) (1-p),
    add_comm (p*c),add_comm (p*(1-c)),← mix,← mix,mix_compl,pair_unit (mix p d c)] at third
  unfold rect
  simp only [one_mul,mul_one]
  unfold mix at *
  linarith only [first,congrArg (a * ·) second,congrArg (b * ·) third]

theorem rect_all : rect p 1 1 1 1 = log 2 - binEntropy p := by
  simpa [joint,Priority.left,side,entropy,second] using rect_joint p 0 0

theorem rect_first :
    rect p a b 1 1 + rect p (1-a) (1-b) 1 1 =
      log 2 - binEntropy p + (binEntropy (mix p a b) + binEntropy (mix p b a))/2 -
        binEntropy ((a+b)/2) := by
  rw [rect_swap,rect_swap p (1-a),rect_split,rect_all,mass_compl,one_mul,one_mul,
    show mass p 1 1 a b = (a+b)/2 by unfold mass mix; ring,
    show ((1:ℝ)+1)/2 = 1 by norm_num,pair_unit]

end Rati.Condensation.NoisyParity.Masks.Local
