/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagMovingBand
import Rati.Condensation.ParityFlagFastLog
import Rati.Condensation.ParityFlagBox

/-!
# Rational verification of an affine pin bound

The certificate contains two pairs of private biases and endpoint
bounds for the cost and saving. Tangencies and cross terms are
computed by the checker.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
open Real Set Rati.Learning

open Priority Fast

variable {p q x y u v z r t w : ℚ}

def allowance (a b x y : ℚ) := max ((b - a) * (x - y)) 0 / 4

theorem allowance_eq (a b x y : ℚ) :
    (allowance a b x y : ℝ) = bump a b x y := by
  unfold allowance bump
  push_cast
  rfl

def tangentCost (r x : ℚ) := -(x * (logs r).lo + (1 - x) * (logs (1 - r)).lo)

theorem tangentCost_le (hr : r ∈ Ioo (0 : ℚ) 1) (hx : x ∈ Icc (0 : ℚ) 1) :
    line r x ≤ (tangentCost r x : ℝ) := by
  have a := (logs_spec hr.1).1
  have b := (logs_spec (sub_pos.mpr hr.2)).1
  push_cast at b
  unfold line tangentCost
  push_cast
  exact neg_le_neg (add_le_add (mul_le_mul_of_nonneg_left a (Rat.cast_nonneg.mpr hx.1))
    (mul_le_mul_of_nonneg_left b (sub_nonneg.mpr (by exact_mod_cast hx.2))))

structure Ends where
  low : ℚ
  high : ℚ

def testTangent (p q x u : ℚ) :=
  let r := (p*x + q*u) / 2
  let b := allowance p q x u
  decide (0 < r ∧ r ≤ 1/2 ∧ 0 ≤ p*x+b ∧ p*x+b ≤ 1 ∧ 0 ≤ q*u+b ∧ q*u+b ≤ 1)

def values (p q x u : ℚ) : Ends :=
  let r := (p*x + q*u) / 2
  let b := allowance p q x u
  ⟨tangentCost r (p*x+b),tangentCost r (q*u+b)⟩

theorem cast_half {x : ℚ} (h : x ≤ 1 / 2) : (x : ℝ) ≤ 1 / 2 := by
  simpa only [Rat.cast_div,Rat.cast_one,Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr h

theorem values_major (ok : testTangent p q x u) :
    Major p q x u (values p q x u).low (values p q x u).high := by
  let r := (p*x+q*u)/2
  simp only [testTangent,decide_eq_true_eq] at ok
  obtain ⟨lo,hi,a,b,c,d⟩ := ok
  have e : r ∈ Ioo (0 : ℚ) 1 := ⟨lo,lt_of_le_of_lt hi (by norm_num)⟩
  have j := tangentCost_le e ⟨a,b⟩
  have k := tangentCost_le e ⟨c,d⟩
  push_cast at j k
  rw [allowance_eq] at j k
  exact ⟨r,⟨Rat.cast_pos.mpr lo,cast_half hi⟩,j,k⟩

structure Costs where
  xa : ℚ
  xb : ℚ
  ya : ℚ
  yb : ℚ

def Costs.real (c : Costs) : Sample := ⟨c.xa,c.xb,c.ya,c.yb⟩

def fees (p q x u y v : ℚ) (f : Ends → ℚ) : Costs :=
  ⟨f (values p q x u),f (values (1-p) (1-q) x u),
   f (values p q y v),f (values (1-p) (1-q) y v)⟩

def testPair (p q x u y v : ℚ) :=
  decide (0 < p ∧ p ≤ q ∧ q < 1 ∧ 0 < u ∧ u ≤ x ∧ x ≤ 1/2 ∧ 0 < v ∧ v ≤ y ∧ y ≤ 1/2) &&
    testTangent p q x u && testTangent (1-p) (1-q) x u &&
    testTangent p q y v && testTangent (1-p) (1-q) y v

theorem testPair_valid (ok : testPair p q x u y v) :
    Pair p q x u y v (fees p q x u y v Ends.low).real (fees p q x u y v Ends.high).real := by
  simp only [testPair,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨hp,pq,hq,hu,ux,hx,hv,vy,hy⟩,a⟩,b⟩,c⟩,d⟩ := ok
  have bu := values_major b
  have du := values_major d
  push_cast at bu du
  refine ⟨?_,values_major a,bu,values_major c,du⟩
  have xp := hu.trans_le ux
  have yp := hv.trans_le vy
  have ub := ux.trans hx
  have vb := vy.trans hy
  constructor
  · exact_mod_cast hp.le
  · exact_mod_cast pq
  · exact_mod_cast hq.le
  · exact ⟨Rat.cast_pos.mpr xp,cast_half hx⟩
  · exact ⟨Rat.cast_pos.mpr hu,cast_half ub⟩
  · exact ⟨Rat.cast_pos.mpr yp,cast_half hy⟩
  · exact ⟨Rat.cast_pos.mpr hv,cast_half vb⟩
  · exact_mod_cast ux
  · exact_mod_cast vy

def reply (p x y : ℚ) := (1 - (1 - p) * x) * y / 2

def message (p x y : ℚ) :=
  (atomLog (x/2)).lo + (atomLog (reply p x y)).lo + (atomLog (1 - x/2 - reply p x y)).lo

def Costs.test (a : Costs) (p x y z r t w : ℚ) : Bool :=
  let U := (a.xa + a.xb) / 2
  let V := (a.ya + (1-x) * a.yb + z) / 2
  let I := (logs 2).lo - tangentCost r p
  decide (0 < p ∧ p < 1 ∧ 0 < r ∧ r < 1 ∧ 0 < x/2 ∧ 0 < reply p x y ∧
    0 < 1-x/2-reply p x y ∧ U + w ≤ I ∧ V + w ≤ I ∧
    U + V + w ≤ message p x y ∧ (logs 2).hi - (binaryLog p).lo - w ≤ t)

theorem Costs.valid {a : Costs} (ok : a.test p x y z r t w) : a.real.Valid p x y z r t w := by
  simp only [test,decide_eq_true_eq] at ok
  obtain ⟨pl,ph,rl,rh,c,d,e,f,g,h,i⟩ := ok
  have l := tangentCost_le ⟨rl,rh⟩ ⟨pl.le,ph.le⟩
  have m := logs_spec (show (0:ℚ) < 2 by decide +kernel)
  have j := part_spec c
  have k := part_spec d
  have o := part_spec e
  have b := bit_spec ⟨pl,ph⟩
  replace f := (Rat.cast_le (K := ℝ)).mpr f
  replace g := (Rat.cast_le (K := ℝ)).mpr g
  replace h := (Rat.cast_le (K := ℝ)).mpr h
  replace i := (Rat.cast_le (K := ℝ)).mpr i
  unfold message at h
  unfold reply at h o k
  push_cast at f g h i j k o m
  constructor <;>
    try simp only [Sample.side,Sample.follow,Costs.real,Priority.entropy,Priority.second]
  · linarith only [f,m.1,l]
  · linarith only [g,m.1,l]
  · linarith only [h,j.1,k.1,o.1]
  linarith only [i,m.2,b.1]

structure Move where
  x : ℚ
  u : ℚ
  y : ℚ
  v : ℚ

def Move.test (m : Move) (p q t u a b : ℚ) : Bool :=
  let l := fees p q m.x m.u m.y m.v Ends.low
  let h := fees p q m.x m.u m.y m.v Ends.high
  let z := allowance (1-m.x) (1-m.u) l.yb h.yb
  let r := (p+q)/2
  testPair p q m.x m.u m.y m.v && decide (0 < r ∧ r < 1) &&
    l.test p m.x m.y z r t a && h.test q m.u m.v z r u b

theorem Move.sound {m : Move} {a b : ℚ} (ok : m.test p q t u a b) : Band p q t u a b := by
  simp only [test,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨h,lo,hi⟩,l⟩,r⟩ := ok
  apply (testPair_valid h).band _ _ (Costs.valid l) (Costs.valid r)
  · exact ⟨Rat.cast_pos.mpr lo,by exact_mod_cast hi⟩
  rw [allowance_eq]
  push_cast
  exact le_rfl

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Check
