/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagWithholding

/-!
# The silence tangent and the quiet prices on a box

The silent mass decreases in each width and increases in the agreement
density. Use the actual extreme values for the logarithm and for the
reserve. Each quiet price needs only one concave secant.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
open Real Set Rati.Learning

open Rati.Condensation.Bracket

open Contact

variable {p X Y R D : Bounds} {n : Noise} {x y r v : ℝ} {θ c ζ ν : ℚ}

def silent (p X Y : Bounds) : Bounds :=
  let b := high p
  ⟨1-X.hi-Y.hi+b.lo*X.hi*Y.hi,1-X.lo-Y.lo+b.hi*X.lo*Y.lo⟩

private theorem mass_anti {x y u v a b : ℝ} (hu : u ≤ x) (hv : v ≤ y)
    (l : 0 ≤ u) (r : 0 ≤ v) (w : a * x ≤ 1) (t : a * v ≤ 1) (e : a ≤ b) :
    1-x-y+a*x*y ≤ 1-u-v+b*u*v := by
  linarith only [mul_nonneg (sub_nonneg.mpr hv) (sub_nonneg.mpr w),
    mul_nonneg (sub_nonneg.mpr hu) (sub_nonneg.mpr t),
    mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right e l) r]

theorem high_eq (n : Noise) : 1+corr n = 2*(1-n.p) := by unfold corr; ring
theorem low_eq (n : Noise) : 1-corr n = 2*n.p := by unfold corr; ring

theorem silent_spec (h : Bound p n.p) (hp : Half p)
    (tx : Bound X x) (hx : Thin X) (ty : Bound Y y) (hy : Thin Y) :
    Bound (silent p X Y) (silence n.p x y) := by
  have t := high_spec h
  have m : ((high p).hi:ℝ) ≤ 2 := by exact_mod_cast hp.high.2
  have e {D : Bounds} (d : Thin D) :
      0 ≤ (D.lo:ℝ) ∧ (D.hi:ℝ) ≤ 1/4 :=
    ⟨(Rat.cast_nonneg.mpr d.1.le),by simpa using (Rat.cast_le (K := ℝ)).mpr d.2⟩
  obtain ⟨xl,xr⟩ := e hx
  obtain ⟨yl,yr⟩ := e hy
  have a := xl.trans tx.1
  have b := yl.trans ty.1
  have prod {g d : ℝ} (lg : g ≤ 2) (lz : 0 ≤ d) (ld : d ≤ 1/4) : g*d ≤ 1 := by
    linarith only [mul_le_mul_of_nonneg_right lg lz,ld]
  have hi := t.2.trans m
  have lo := t.1.trans hi
  simp only [Bound,Holds,silent,silence,← high_eq]
  push_cast
  exact ⟨mass_anti tx.2 ty.2 a b (prod lo (a.trans tx.2) xr)
      (prod lo b (ty.2.trans yr)) t.1,
    mass_anti tx.1 ty.1 xl yl (prod hi a (tx.2.trans xr))
      (prod hi yl (ty.1.trans (ty.2.trans yr))) t.2⟩

def tangent (p X Y : Bounds) := 1 + lg (silent p X Y)

def fee (p X Y : Bounds) (c ζ ν : ℚ) :=
  let b := high p
  let d := c*c/(2*ζ^2)
  (point (2*ζ) - (1-silent p X Y))*point d - point 0.6932*b -
    point ν*b*X*Y - X*Y*point ((d-ν)^2/2)

theorem fee_spec (h : Bound p n.p) (hp : Half p)
    (tx : Bound X x) (hx : Thin X) (ty : Bound Y y) (hy : Thin Y) :
    Bound (fee p X Y c ζ ν) (reserveFee (1+corr n) c x y ζ ν) := by
  let d := c*c/(2*ζ^2)
  have e := high_spec h
  have u := (exact_point (2*ζ)).sub (one.sub (silent_spec h hp tx hx ty hy))
  have t := ((u.mul (exact_point d)).sub ((exact_point 0.6932).mul e)).sub
    ((((exact_point ν).mul e).mul tx).mul ty)
  have s := t.sub ((tx.mul ty).mul (exact_point ((d-ν)^2/2)))
  unfold d at s
  push_cast at s
  convert s using 1
  · rfl
  simp only [reserveFee,silence,← high_eq]
  norm_num
  ring

def paid (r z : ℚ) := Fast.atomLog (1-z) + point r * Fast.binaryLog z

private theorem paid_spec (r : ℚ) (h : θ ∈ Ioo (0 : ℚ) 1) :
    Bound (paid r θ) (payment r θ) := by
  have a : Bound (Fast.atomLog (1-θ)) (negMulLog ((1-θ:ℚ):ℝ)) := Fast.part_spec (one_sub_mem h).1
  have b : Bound (Fast.binaryLog θ) (binEntropy θ) := Fast.bit_spec h
  push_cast at a
  exact a.add ((exact_point r).mul b)

def base (R D : Bounds) (θ : ℚ) :=
  (paid R.lo θ - paid R.lo D.hi).lo / (θ-D.hi)

theorem base_lower (h : Bound D v) (hd : Half D) (t : Bound R r) (hr : 0 ≤ R.lo)
    (ht : θ ∈ Ioo (0 : ℚ) 1) (cut : 1 / 2 ≤ θ) (gap : D.hi < 1 - θ) :
    (base R D θ : ℝ) ≤ secant r θ v := by
  have hw : D.hi ∈ Ioo (0:ℚ) 1 := ⟨hd.1.trans_le h.order,hd.lt⟩
  have s := (paid_spec R.lo ht).sub (paid_spec R.lo hw)
  have l : (1:ℝ) / 2 ≤ θ := by simpa using (Rat.cast_le (K := ℝ)).mpr cut
  have u : (D.hi:ℝ) < 1-θ := by simpa using (Rat.cast_lt (K := ℝ)).mpr gap
  have f : (D.hi:ℝ) < θ := by linarith
  apply le_trans _ (secant_bound (Rat.cast_nonneg.mpr hr) t.1 l (h.pos hd.1).le h.2 f u.le)
  rw [base,secant]
  push_cast
  exact div_le_div_of_nonneg_right s.1 (sub_nonneg.mpr f.le)

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
