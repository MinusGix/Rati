/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagDiscountBox

/-!
# Rational lower bounds for marked rows

Compute the largest allowed income from seven endpoint comparisons.
Use only lower bounds for the entropy terms. The rectangular rebate
is subtracted exactly.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
open Real Set Rati.Learning

open Fast

variable {p θ c r τ w y : ℚ} {X Y : Mark}

def own (r w : ℚ) := (1+r)*(atomLog w).lo
def splitCost (r c p : ℚ) :=
  let a := (atomLog p).lo
  a + r*(a + (atomLog c).lo + (atomLog (1-c-p)).lo)
def ordinary (r w : ℚ) := (atomLog w).lo + r*(binaryLog w).lo

private theorem own_le (hr : 0 ≤ r) (hw : 0 < w) :
    (own r w : ℝ) ≤ dominant r w := by
  unfold own dominant
  push_cast
  exact mul_le_mul_of_nonneg_left (part_spec hw).1
    (add_nonneg zero_le_one (Rat.cast_nonneg.mpr hr))

private theorem split_le (hr : 0 ≤ r) (hc : 0 < c) (hp : 0 < p) (h : p < 1 - c) :
    (splitCost r c p : ℝ) ≤ packed r c p := by
  have k := (part_spec hp).1
  have e := (part_spec (sub_pos.mpr h)).1
  unfold splitCost packed
  push_cast at e ⊢
  exact add_le_add k (mul_le_mul_of_nonneg_left (add_le_add
    (add_le_add k (part_spec hc).1) e) (Rat.cast_nonneg.mpr hr))

private theorem ordinary_le (hr : 0 ≤ r) (hw : w ∈ Ioo (0 : ℚ) 1) :
    (ordinary r w : ℝ) ≤ FlagBound.binary r w := by
  unfold ordinary FlagBound.binary
  push_cast
  exact add_le_add (part_spec hw.1).1
    (mul_le_mul_of_nonneg_left (bit_spec hw).1 (Rat.cast_nonneg.mpr hr))

private theorem packed_zero (hr : 0 ≤ r) (hc : c ∈ Ioo (0 : ℚ) 1) :
    ((r * (binaryLog c).lo : ℚ) : ℝ) ≤ packed r c 0 := by
  rw [packed,negMulLog_zero,zero_add,zero_add,sub_zero,
    ← binEntropy_eq_negMulLog_add_negMulLog_one_sub]
  push_cast
  exact mul_le_mul_of_nonneg_left (bit_spec hc).1 (Rat.cast_nonneg.mpr hr)

def income (p θ c r τ : ℚ) (X Y : Mark) :=
  let x := X.mass
  let all := p*X.off+(1-p)*X.on
  let rebate := x*Y.mass*τ
  min (min all (min (x*own r p+(1-p)*X.on) (x*own r (1-c)+c*X.on)))
    (min (min (x*(r*(binaryLog c).lo)+all)
       (x*splitCost r c p+(1-p)*X.on))
       (min (x*ordinary r (1-c)+c*X.on) (x*ordinary r (1-θ)+θ*X.on)) - rebate)

theorem income_ok (hp : 0 < p) (hc : c ∈ Ioo (0 : ℚ) 1) (le : p < 1 - c)
    (ht : θ ∈ Ioo (0 : ℚ) 1) (hr : 0 ≤ r) (hx : 0 < X.mass) (order : X.on ≤ X.off) :
    Income p θ c r τ X.real (X.real.mass * Y.real.mass) (income p θ c r τ X Y) := by
  have k := le_refl (income p θ c r τ X Y)
  conv_rhs at k => unfold income
  simp only [le_min_iff,le_sub_iff_add_le] at k
  obtain ⟨⟨full,a,b⟩,⟨d,e⟩,f,g⟩ := k
  replace full := (Rat.cast_le (K := ℝ)).mpr full
  replace a := (Rat.cast_le (K := ℝ)).mpr a
  replace b := (Rat.cast_le (K := ℝ)).mpr b
  replace d := (Rat.cast_le (K := ℝ)).mpr d
  replace e := (Rat.cast_le (K := ℝ)).mpr e
  replace f := (Rat.cast_le (K := ℝ)).mpr f
  replace g := (Rat.cast_le (K := ℝ)).mpr g
  have u := own_le hr hp
  have v := own_le hr (sub_pos.mpr hc.2)
  have i := packed_zero hr hc
  have j := ordinary_le hr (Interval.one_sub_mem hc)
  have l := ordinary_le hr (Interval.one_sub_mem ht)
  push_cast at full a b d e f g v i j l
  have m := (Rat.cast_pos (K := ℝ) |>.mpr hx).le
  refine ⟨Rat.cast_pos.mpr hx,Rat.cast_le.mpr order,full,?_,?_,?_,?_,?_,?_⟩
  · exact a.trans (add_le_add (mul_le_mul_of_nonneg_left u m) le_rfl)
  · exact b.trans (add_le_add (mul_le_mul_of_nonneg_left v m) le_rfl)
  · exact d.trans (add_le_add (mul_le_mul_of_nonneg_left i m) le_rfl)
  · exact e.trans (add_le_add (mul_le_mul_of_nonneg_left (split_le hr hc.1 hp le) m) le_rfl)
  · exact f.trans (add_le_add (mul_le_mul_of_nonneg_left j m) le_rfl)
  exact g.trans (add_le_add (mul_le_mul_of_nonneg_left l m) le_rfl)

def capacity (p r τ y : ℚ) :=
  let u := 2*(1-p)*y
  decide (0 < u ∧ u < 1 ∧ y*τ ≤ r*(binaryLog u).lo)

theorem capacity_ok (hr : 0 ≤ r) (ok : capacity p r τ y) : Capacity p r τ y := by
  simp only [capacity,decide_eq_true_eq] at ok
  obtain ⟨a,b,d⟩ := ok
  have u := (Rat.cast_lt (K := ℝ)).mpr b
  have t := (Rat.cast_le (K := ℝ)).mpr d
  have v := (bit_spec ⟨a,b⟩).1
  push_cast at t u v
  exact ⟨u.le,t.trans (mul_le_mul_of_nonneg_left v (Rat.cast_nonneg.mpr hr))⟩

def discounts (p θ c K τ : ℚ) (A B : Rate) (X Y : Mark) (z : ℚ) : Bool :=
  let m := z + income p θ c A.price τ X Y + income p θ c B.price τ Y X
  decide (0 < m) && decide (collision K (2*p) X Y X.off Y.off < m) &&
    decide (collision K (2*(1-p)) X Y X.on Y.on < m + X.mass*Y.mass*τ)

def marked (X : Mark) := decide (0 < X.mass ∧ X.on ≤ X.off)

variable {A B : Rate} {K z : ℚ}

theorem discounts_ok (hp : p ∈ Ioo (0 : ℚ) 1) (ht : θ ∈ Ioo (0 : ℚ) 1)
    (hc : c ∈ Ioo (0 : ℚ) 1) (le : p < 1 - c) (a : 0 ≤ A.price) (b : 0 ≤ B.price)
    (hx : marked X) (hy : marked Y)
    (l : checks p θ K A Y) (r : checks p θ K B X)
    (s : capacity p A.price τ Y.mass) (t : capacity p B.price τ X.mass)
    (e : discounts p θ c K τ A B X Y z) :
    Discount p θ c K τ A.real B.real X.real Y.real z := by
  simp only [marked,decide_eq_true_eq] at hx hy
  simp only [discounts,Bool.and_eq_true,decide_eq_true_eq] at e
  have first := Rat.cast_pos (K := ℝ) |>.mpr e.1.1
  have off := fits (mul_pos (by decide +kernel : (0:ℚ) < 2) hp.1) hx.1.le hy.1.le e.1.2
  have on := fits (mul_pos (by decide +kernel : (0:ℚ) < 2) (sub_pos.mpr hp.2))
    hx.1.le hy.1.le e.2
  push_cast at first off on
  have cut := Ioo_subset_Ico_self ht
  exact ⟨screens hp cut a hy.1.le l,screens hp cut b hx.1.le r,capacity_ok a s,capacity_ok b t,
    _,_,income_ok hp.1 hc le ht a hx.1 hx.2,income_ok hp.1 hc le ht b hy.1 hy.2,first,off,on⟩

def face (p θ c K τ : ℚ) (A B : Rate) (X X' Y Y' : Mark) (z : ℚ) :=
  (checks p θ K A Y && checks p θ K A Y' && checks p θ K B X && checks p θ K B X') &&
  (capacity p A.price τ Y.mass && capacity p A.price τ Y'.mass &&
    capacity p B.price τ X.mass && capacity p B.price τ X'.mass) &&
  (discounts p θ c K τ A B X Y z && discounts p θ c K τ A B X Y' z &&
    discounts p θ c K τ A B X' Y z && discounts p θ c K τ A B X' Y' z)

theorem face_ok {X' Y' : Mark} (hp : p ∈ Ioo (0 : ℚ) 1) (ht : θ ∈ Ioo (0 : ℚ) 1)
    (hc : c ∈ Ioo (0 : ℚ) 1) (le : p < 1 - c) (ha : 0 ≤ A.price) (hb : 0 ≤ B.price)
    (a : marked X) (b : marked X') (d : marked Y) (e : marked Y')
    (h : face p θ c K τ A B X X' Y Y' z) :
    Face p θ c K τ A.real B.real X.real X'.real Y.real Y'.real z := by
  simp only [face,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨⟨l,l'⟩,r⟩,r'⟩,⟨⟨⟨s,s'⟩,t⟩,t'⟩⟩,⟨⟨⟨i,j⟩,k⟩,f⟩⟩ := h
  exact ⟨discounts_ok hp ht hc le ha hb a d l r s t i,
    discounts_ok hp ht hc le ha hb a e l' r s' t j,
    discounts_ok hp ht hc le ha hb b d l r' s t' k,
    discounts_ok hp ht hc le ha hb b e l' r' s' t' f⟩

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
