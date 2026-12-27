/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityGainBounds
import Rati.Condensation.ParityFill

/-!
# Transferring mark probability between the two senders
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Interactive
open Real Set Priority Weak TwoReader

variable (n : Noise) {q r x y : ℝ}

private theorem dJoint (u : q ∈ Ioc (0 : ℝ) (1 / 2)) (v : r ∈ Ioc (0 : ℝ) (1 / 2)) :
    HasDerivAt (joint n.p q) (-marginalGain n (q/2) (r/2)/2) r := by
  have a : q ∈ Ioo (0 : ℝ) 1 := ⟨u.1,by linarith only [u.2]⟩
  have b : r ∈ Ioo (0 : ℝ) 1 := ⟨v.1,by linarith only [v.2]⟩
  have k := weighted_deriv_right n (α := 0) (β := 0) a b
  rw [marginal_eq n
    (show q/2 ∈ Ioc (0 : ℝ) (1/4) by constructor <;> linarith only [u.1,u.2])
    (show r/2 ∈ Ioc (0 : ℝ) (1/4) by constructor <;> linarith only [v.1,v.2])]
  rw [neg_neg,show 2*(q/2) = q by ring,show 2*(r/2) = r by ring]
  rw [show weighted n 0 0 q = joint n.p q from funext fun t => by simp [weighted]] at k
  exact k

/-- On the small square, increasing one mark reduces the marginal
benefit of increasing the other. -/
theorem supermodular (a : 0 < q) (b : q ≤ r) (c : r ≤ 1 / 2) :
    2 * joint n.p q r ≤ joint n.p q q + joint n.p r r := by
  have h : joint n.p r q - joint n.p q q ≤ joint n.p r r - joint n.p q r := by
    apply increasing (f := fun y => joint n.p r y - joint n.p q y) b
    intro y hy
    have u : y ∈ Ioc (0 : ℝ) (1 / 2) := ⟨a.trans_le hy.1,hy.2.trans c⟩
    refine ⟨_,(dJoint n ⟨a.trans_le b,c⟩ u).sub (dJoint n ⟨a,b.trans c⟩ u),?_⟩
    have k : -marginalGain n (q/2) (y/2) ≤ -marginalGain n (r/2) (y/2) := by
      apply increasing (f := fun t => -marginalGain n t (y/2)) (by linarith only [b])
      intro t ht
      obtain ⟨_,d,l,_⟩ := marginal_left_bound n
        (show t ∈ Icc (0 : ℝ) (1/4) by constructor <;> linarith only [ht.1,ht.2,a,c])
        (show y/2 ∈ Icc (0 : ℝ) (1/4) by constructor <;> linarith only [u.1,u.2])
      exact ⟨_,d.neg,neg_nonneg.mpr l⟩
    linarith only [k]
  rw [joint_swap n.p r q] at h
  linarith only [h]

/-- A symmetric separately concave function with supermodular
corners is minimized at the endpoints of this anti-diagonal. -/
private theorem chord {f : ℝ → ℝ → ℝ} {a b : ℝ} (hq : q ∈ Ioo (0 : ℝ) 1)
    (hr : r ∈ Ioo (0 : ℝ) 1) (ha : 0 ≤ a) (hb : 0 ≤ b) (sum : a + b = 1)
    (l : ∀ y ∈ Ioo (0 : ℝ) 1, ConcaveOn ℝ (Ioo (0 : ℝ) 1) (fun x => f x y))
    (k : ∀ x ∈ Ioo (0 : ℝ) 1, ConcaveOn ℝ (Ioo (0 : ℝ) 1) (f x))
    (symm : f r q = f q r) (sup : 2 * f q r ≤ f q q + f r r) :
    f q r ≤ f (a*q+b*r) (a*r+b*q) := by
  have y : a*r+b*q ∈ Ioo (0 : ℝ) 1 := convex_Ioo _ _ hr hq ha hb sum
  have u := (l _ y).2 hq hr ha hb sum
  have v := (k _ hq).2 hr hq ha hb sum
  have w := (k _ hr).2 hr hq ha hb sum
  simp only [smul_eq_mul,symm] at u v w
  refine le_trans ?_ u
  have e : f q r = (a+b)^2 * f q r := by rw [sum,one_pow,one_mul]
  linarith only [e,mul_le_mul_of_nonneg_left v ha,mul_le_mul_of_nonneg_left w hb,
    mul_le_mul_of_nonneg_left sup (mul_nonneg ha hb)]

/-- Spreading a fixed total probability between the two marks more
unevenly reduces the remaining dependence. The same bound applies
to any smaller total within the original interval. -/
theorem spread (u : 0 < q) (v : r ≤ 1 / 2) (hx : q ≤ x) (hy : q ≤ y)
    (h : x + y ≤ q + r) : joint n.p q r ≤ joint n.p x y := by
  have b : q ≤ r := by linarith only [hx,hy,h]
  rcases b.eq_or_lt with eq|lt
  · exact joint_anti n (by linarith) (by linarith) (by linarith) (by linarith)
  let a := (r-x)/(r-q)
  let c := (x-q)/(r-q)
  have p : 0 ≤ a := div_nonneg (by linarith only [h,hy]) (sub_nonneg.mpr b)
  have k : 0 ≤ c := div_nonneg (sub_nonneg.mpr hx) (sub_nonneg.mpr b)
  have e : a+c = 1 := by
    unfold a c
    rw [← add_div,sub_add_sub_cancel,div_self (sub_ne_zero.mpr lt.ne')]
  have z := chord (f := joint n.p) ⟨u,by linarith⟩ ⟨u.trans_le b,by linarith⟩ p k e
    (fun _ hy => joint_concave_left n hy.2) (fun _ hx => joint_concave_right n hx.2)
    (joint_swap _ _ _) (supermodular n u b v)
  have ax : a*q+c*r = x := by unfold a c; field_simp; ring
  have ay : a*r+c*q = q+r-x := by unfold a c; field_simp; ring
  rw [ax,ay] at z
  exact z.trans (joint_anti n le_rfl (by linarith) (by linarith) (by linarith))

end Rati.Condensation.NoisyParity.Masks.Interactive
