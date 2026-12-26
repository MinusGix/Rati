/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagDiscount

/-!
# Eight corners with a uniform rebate

Hold the rebate fixed. Its total on a full overlap is xyτ, affine
in either width separately. In the noise direction only the two
densities and the available budget change.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

variable {p q θ c K τ z w s t : ℝ} {A B : Tariff} {X Y W : Bid}

theorem Discount.mix_left (m : Mix s t) (hp : p ≤ 1) (hB : 0 ≤ B.rate) (ht : θ ≤ 1)
    (h : Discount p θ c K τ A B X Y z) (k : Discount p θ c K τ A B W Y z) :
    Discount p θ c K τ A B (mix s t X W) Y z := by
  obtain ⟨i,j,ci,cj,hz,ho,hp'⟩ := h.gap
  obtain ⟨l,o,cl,co,kz,ko,kp⟩ := k.gap
  refine ⟨h.rows,⟨Allows.mix m h.cols.1 k.cols.1 hB ht,Allows.mix m h.cols.2 k.cols.2 hB ht⟩,
    h.rowCap,Capacity.mix m hp ci.pos.le cl.pos.le hB h.colCap k.colCap,
    s*i+t*l,s*j+t*o,?_,?_,?_,?_,?_⟩
  · rw [show (mix s t X W).mass * Y.mass = s*(X.mass*Y.mass)+t*(W.mass*Y.mass) by
      unfold mix; ring]
    exact Income.mix m ci cl
  · have g : mix s t Y Y = Y := by simp [mix,m.same]
    rw [show Y.mass * (mix s t X W).mass = s*(Y.mass*X.mass)+t*(Y.mass*W.mass) by
      unfold mix; ring]
    simpa only [g] using Income.mix m cj co
  · linarith only [m.strict hz kz,m.same z]
  · unfold Fits at ho ko ⊢
    simp only [mix]
    linarith only [m.strict ho ko,m.same z]
  unfold Fits at hp' kp ⊢
  simp only [mix]
  linarith only [m.strict hp' kp,m.same z]

theorem Discount.mix_right (m : Mix s t) (hp : p ≤ 1) (hA : 0 ≤ A.rate) (ht : θ ≤ 1)
    (h : Discount p θ c K τ A B X Y z) (k : Discount p θ c K τ A B X W z) :
    Discount p θ c K τ A B X (mix s t Y W) z :=
  (Discount.mix_left m hp hA ht h.flip k.flip).flip

theorem Discount.noise (m : Mix s t) (hp : p ∈ Icc (0 : ℝ) (1 - c))
    (hq : q ∈ Icc (0 : ℝ) (1 - c)) (hc : 0 ≤ c)
    (ha : 0 ≤ A.rate) (hb : 0 ≤ B.rate) (ht : θ ≤ 1)
    (l : Discount p θ c K τ A B X Y z) (k : Discount q θ c K τ A B X Y w) :
    Discount (s*p+t*q) θ c K τ A B X Y (s*z+t*w) := by
  have pl : p ≤ 1 := by linarith only [hp.2,hc]
  have ql : q ≤ 1 := by linarith only [hq.2,hc]
  have hg := mul_nonneg zero_le_two hp.1
  have hh := mul_nonneg zero_le_two hq.1
  have hg' := mul_nonneg zero_le_two (sub_nonneg.mpr pl)
  have hh' := mul_nonneg zero_le_two (sub_nonneg.mpr ql)
  have off : 2*(s*p+t*q) = s*(2*p)+t*(2*q) := by ring
  have on : 2*(1-(s*p+t*q)) = s*(2*(1-p))+t*(2*(1-q)) := by linarith only [m.sum]
  obtain ⟨i,j,ci,cj,lp,lo,lu⟩ := l.gap
  obtain ⟨f,o,cf,co,kp,ko,ku⟩ := k.gap
  have a := ci.pos.le
  have b := cj.pos.le
  refine ⟨?_,?_,Capacity.noise m pl ql b ha l.rowCap k.rowCap,
    Capacity.noise m pl ql a hb l.colCap k.colCap,s*i+t*f,s*j+t*o,
    Income.noise m hp hq ha ci cf,Income.noise m hp hq hb cj co,?_,?_,?_⟩
  · unfold Screens
    rw [off,on]
    exact ⟨Allows.density m hg hh b ha ht l.rows.1 k.rows.1,
      Allows.density m hg' hh' b ha ht l.rows.2 k.rows.2⟩
  · unfold Screens
    rw [off,on]
    exact ⟨Allows.density m hg hh a hb ht l.cols.1 k.cols.1,
      Allows.density m hg' hh' a hb ht l.cols.2 k.cols.2⟩
  · linarith only [m.strict lp kp]
  · rw [off]
    convert Fits.density m hg hh a b lo ko using 1
    ring
  rw [on]
  convert Fits.density m hg' hh' a b lu ku using 1
  linarith only [m.same (X.mass*Y.mass*τ)]

structure Face (p θ c K τ : ℝ) (A B : Tariff) (X X' Y Y' : Bid) (z : ℝ) : Prop where
  ll : Discount p θ c K τ A B X Y z
  lr : Discount p θ c K τ A B X Y' z
  rl : Discount p θ c K τ A B X' Y z
  rr : Discount p θ c K τ A B X' Y' z

variable {X' Y' : Bid}

theorem Face.noise (m : Mix s t) (hp : p ∈ Icc (0 : ℝ) (1 - c))
    (hq : q ∈ Icc (0 : ℝ) (1 - c)) (hc : 0 ≤ c)
    (ha : 0 ≤ A.rate) (hb : 0 ≤ B.rate) (ht : θ ≤ 1)
    (l : Face p θ c K τ A B X X' Y Y' z) (k : Face q θ c K τ A B X X' Y Y' w) :
    Face (s*p+t*q) θ c K τ A B X X' Y Y' (s*z+t*w) :=
  ⟨Discount.noise m hp hq hc ha hb ht l.ll k.ll,
    Discount.noise m hp hq hc ha hb ht l.lr k.lr,
    Discount.noise m hp hq hc ha hb ht l.rl k.rl,
    Discount.noise m hp hq hc ha hb ht l.rr k.rr⟩

theorem Face.fill {x y : ℝ} (h : Face p θ c K τ A B X X' Y Y' z)
    (hp : p ≤ 1) (ha : 0 ≤ A.rate) (hb : 0 ≤ B.rate) (ht : θ ≤ 1)
    (hx : x ∈ Icc X.mass X'.mass) (hy : y ∈ Icc Y.mass Y'.mass) :
    ∃ U V : Bid, U.mass = x ∧ V.mass = y ∧ Discount p θ c K τ A B U V z := by
  obtain ⟨l,r,m,e⟩ := mix_exists hx
  obtain ⟨i,j,v,f⟩ := mix_exists hy
  exact ⟨mix l r X X',mix i j Y Y',e.symm,f.symm,
    Discount.mix_right v hp ha ht (Discount.mix_left m hp hb ht h.ll h.rl)
      (Discount.mix_left m hp hb ht h.lr h.rr)⟩

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
