/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBalance

/-!
# Prices near the moving optimum

Subtracting the exact value at the optimal marks gives a margin that
vanishes at the pin. On each quadrant, outward derivative signs at the
outer edges suffice. The signs on specific intervals are checked separately.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority
open Real Set

variable (n : Noise) {q r t α β : ℝ}

/-- A weighted sum of the three costs, with joint coefficient one. -/
def weighted (α β q r : ℝ) := joint n.p q r + α * left n.p q r + β * side n.p q

private theorem scaled {a : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun x => binEntropy (a*x)) := by
  refine ⟨convex_Ioo _ _,?_⟩
  intro x hx y hy u v hu hv sum
  have inside (z : ℝ) (hz : z ∈ Ioo (0 : ℝ) 1) : a*z ∈ Icc (0 : ℝ) 1 :=
    ⟨(mul_pos ha.1 hz.1).le,(mul_le_of_le_one_right ha.1.le hz.2.le).trans ha.2.le⟩
  have h := strictConcave_binEntropy.concaveOn.2 (inside x hx) (inside y hy) hu hv sum
  simp only [smul_eq_mul] at h ⊢
  rwa [show a*(u*x+v*y) = u*(a*x)+v*(a*y) by ring]

private theorem p_unit : n.p ∈ Ioo (0 : ℝ) 1 := ⟨n.pos,by linarith [n.small]⟩

private theorem d_unit : 1-n.p ∈ Ioo (0 : ℝ) 1 :=
  ⟨by linarith [n.small],by linarith [n.pos]⟩

theorem weighted_concave_left (hr : r < 1) (ha : 0 ≤ α) (hb : 0 ≤ β) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun x => weighted n α β x r) := by
  have a : ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun x => left n.p x r) := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x _ y _ u v _ _ sum
    simp only [left,smul_eq_mul]
    apply le_of_eq
    linear_combination ((binEntropy (n.p*r) + binEntropy ((1-n.p)*r))/2)*sum
  have b : ConcaveOn ℝ (Ioo (0 : ℝ) 1) (side n.p) := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy u v hu hv sum
    have h := (scaled (p_unit n)).2 hx hy hu hv sum
    have k := (scaled (d_unit n)).2 hx hy hu hv sum
    simp only [side,smul_eq_mul] at h k ⊢
    linarith only [h,k]
  exact ((joint_concave_left n hr).add (a.smul ha)).add (b.smul hb)

theorem weighted_concave_right (hq : q < 1) (ha : 0 ≤ α) :
    ConcaveOn ℝ (Ioo (0 : ℝ) 1) (weighted n α β q) := by
  have a : ConcaveOn ℝ (Ioo (0 : ℝ) 1) (left n.p q) := by
    refine ⟨convex_Ioo _ _,?_⟩
    intro x hx y hy u v hu hv sum
    have h := (scaled (p_unit n)).2 hx hy hu hv sum
    have k := (scaled (d_unit n)).2 hx hy hu hv sum
    simp only [left,smul_eq_mul] at h k ⊢
    linarith only [h,mul_le_mul_of_nonneg_left k (sub_pos.mpr hq).le]
  exact ((joint_concave_right n hq).add (a.smul ha)).add
    (concaveOn_const (β * side n.p q) (convex_Ioo _ _))

/-- Derivative of binary entropy on the interior of the unit interval. -/
def binSlope (x : ℝ) := log (1-x) - log x

/-- Twice the partial derivative with respect to the first mark. -/
def slopeQ (α β q r : ℝ) :=
  let d := 1-n.p
  let s := q/2
  let v := second n.p q r
  let z := 1-s-v
  (1+β)*(n.p*binSlope (n.p*q) + d*binSlope (d*q)) - (log z-log s-d*r*(log z-log v))
    - (1+α)*binEntropy (d*r)

/-- Twice the partial derivative with respect to the second mark. -/
def slopeR (α q r : ℝ) :=
  let d := 1-n.p
  let v := second n.p q r
  let z := 1-q/2-v
  (1+α)*(n.p*binSlope (n.p*r) + (1-q)*d*binSlope (d*r)) - (1-d*q)*(log z-log v)

private theorem deriv_scaled {a x : ℝ} (ha : a ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun z => binEntropy (a*z)) (binSlope (a*x)*a) x := by
  have h : a*x < 1 := (mul_le_of_le_one_right ha.1.le hx.2.le).trans_lt ha.2
  simpa only [binSlope, Function.comp_def, mul_one] using
    (hasDerivAt_binEntropy (mul_pos ha.1 hx.1).ne' h.ne).comp x ((hasDerivAt_id' x).const_mul a)

private theorem positive (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    0 < second n.p q r ∧ 0 < 1-q/2-second n.p q r := by
  have bound : (1-n.p)*q < 1 :=
    (mul_le_of_le_one_right (d_unit n).1.le hq.2.le).trans_lt (d_unit n).2
  unfold second
  constructor
  · exact half_pos (mul_pos (sub_pos.mpr bound) hr.1)
  · linarith only [hq.2,hr.2,mul_pos (mul_pos (d_unit n).1 hq.1) hr.1]

private theorem entropy_deriv {s v : ℝ → ℝ} {x a b : ℝ}
    (ds : HasDerivAt s a x) (dv : HasDerivAt v b x)
    (hs : 0 < s x) (hv : 0 < v x) (hz : 0 < 1 - s x - v x) :
    HasDerivAt (fun y => negMulLog (s y) + negMulLog (v y) + negMulLog (1-s y-v y))
      (a*(log (1-s x-v x)-log (s x)) + b*(log (1-s x-v x)-log (v x))) x := by
  have dz := (ds.const_sub 1).sub dv
  have h := (((hasDerivAt_negMulLog hs.ne').comp x ds).add
    ((hasDerivAt_negMulLog hv.ne').comp x dv)).add ((hasDerivAt_negMulLog hz.ne').comp x dz)
  refine h.congr_deriv ?_
  ring

theorem weighted_deriv_left (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (fun x => weighted n α β x r) (slopeQ n α β q r / 2) q := by
  have a := ((((hasDerivAt_id' q).const_sub 1).mul_const
    (binEntropy ((1-n.p)*r))).const_add (binEntropy (n.p*r))).div_const 2
  have b := ((deriv_scaled (p_unit n) hq).add (deriv_scaled (d_unit n) hq)).div_const 2
  obtain ⟨v,z⟩ := positive n hq hr
  have ds := (hasDerivAt_id' q).div_const 2
  have dv : HasDerivAt (fun x => second n.p x r) (-((1-n.p)*1)*r/2) q :=
    ((((hasDerivAt_id' q).const_mul (1-n.p)).const_sub 1).mul_const r).div_const 2
  have h := entropy_deriv ds dv (half_pos hq.1) v z
  have j := ((a.const_add (log 2 - binEntropy n.p)).add b).sub h
  refine ((j.add (a.const_mul α)).add (b.const_mul β)).congr_deriv ?_
  unfold slopeQ
  ring

theorem weighted_deriv_right (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1) :
    HasDerivAt (weighted n α β q) (slopeR n α q r / 2) r := by
  obtain ⟨v,z⟩ := positive n hq hr
  have a := ((deriv_scaled (p_unit n) hr).add
    ((deriv_scaled (d_unit n) hr).const_mul (1-q))).div_const 2
  have dv : HasDerivAt (second n.p q) ((1-(1-n.p)*q)*1/2) r :=
    ((hasDerivAt_id' r).const_mul (1-(1-n.p)*q)).div_const 2
  have h := entropy_deriv (hasDerivAt_const r (q/2)) dv (half_pos hq.1) v z
  have j := ((a.const_add (log 2 - binEntropy n.p)).add_const (side n.p q)).sub h
  refine ((j.add (a.const_mul α)).add_const (β * side n.p q)).congr_deriv ?_
  unfold slopeR
  ring

/-- The sign test on the outer edge of the quadrant containing x.
The other end of the interval is the exact optimal mark c. -/
def Outward (g : ℝ → ℝ) (c x : ℝ) : Prop :=
  (∃ e ∈ Ioo (0 : ℝ) 1, e ≤ x ∧ x ≤ c ∧ g e ≤ 0) ∨
  (∃ e ∈ Ioo (0 : ℝ) 1, x ≤ e ∧ c ≤ x ∧ 0 ≤ g e)

private theorem toward {f g : ℝ → ℝ} {c x : ℝ}
    (conc : ConcaveOn ℝ (Ioo (0 : ℝ) 1) f)
    (der : ∀ y ∈ Ioo (0 : ℝ) 1, HasDerivAt f (g y / 2) y)
    (hc : c ∈ Ioo (0 : ℝ) 1) (hx : x ∈ Ioo (0 : ℝ) 1)
    (sign : Outward g c x) : f c ≤ f x := by
  have anti := conc.antitoneOn_deriv (fun y hy => (der y hy).differentiableAt)
  rcases sign with ⟨e,he,le,lt,neg⟩ | ⟨e,he,le,lt,pos⟩
  · rcases lt.eq_or_lt with rfl | lt
    · exact le_rfl
    apply (slope_nonpos_iff_of_le lt.le).mp
    exact (conc.slope_le_deriv hx hc lt (der x hx).differentiableAt).trans
      ((anti he hx le).trans ((der e he).deriv.trans_le (by linarith only [neg])))
  · rcases lt.eq_or_lt with rfl | lt
    · exact le_rfl
    apply (slope_nonneg_iff_of_le lt.le).mp
    exact le_trans ((show 0 ≤ g e / 2 by positivity).trans_eq (der e he).deriv.symm)
      ((anti hx he le).trans (conc.deriv_le_slope hc hx lt (der x hx).differentiableAt))

/-- Move first to the optimal q with r fixed, then to the optimal r.
One price pair suffices throughout the selected quadrant. -/
theorem Pinned.weighted_lower {m : Noise} (root : Pinned m t) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (hq : q ∈ Ioo (0 : ℝ) 1) (hr : r ∈ Ioo (0 : ℝ) 1)
    (leftEdge : Outward (fun x => slopeQ m α β x r) (firstMark m t) q)
    (rightEdge : Outward (slopeR m α (firstMark m t)) (secondMark m t) r) :
    0 ≤ joint m.p q r - t + α * (left m.p q r - t) + β * (side m.p q - t) := by
  obtain ⟨pos,lt,hi⟩ := root.biases
  have u : firstMark m t ∈ Ioo (0 : ℝ) 1 := ⟨pos,lt.trans hi⟩
  have v : secondMark m t ∈ Ioo (0 : ℝ) 1 := ⟨pos.trans lt,hi⟩
  have l := toward (weighted_concave_left m hr.2 ha hb)
    (fun _ hx => weighted_deriv_left m hx hr) u hq leftEdge
  have k := toward (weighted_concave_right (β := β) m u.2 ha)
    (fun _ hy => weighted_deriv_right m u hy) v hr rightEdge
  have h := k.trans l
  unfold weighted at h
  rw [root.costs.1,root.costs.2.1,root.costs.2.2] at h
  linarith only [h]

end Rati.Condensation.NoisyParity.Masks.Priority
