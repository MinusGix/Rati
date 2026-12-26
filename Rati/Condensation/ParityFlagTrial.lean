/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagAffine
import Rati.Condensation.ParityPinning

/-!
# A concave message entropy along a decreasing trial

Interpolate the two private biases linearly while the noise grows.
The reply probability is above its chord. Relative to the chord,
the extra mass moves from the larger silent atom to the smaller
reply atom. This increases the entropy.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

open Priority

variable {s t p q x u y v : ℝ}

structure Trial (p q x u y v : ℝ) : Prop where
  noise : 0 ≤ p
  ordered : p ≤ q
  unit : q ≤ 1
  first : x ∈ Ioc (0 : ℝ) (1 / 2)
  next : u ∈ Ioc (0 : ℝ) (1 / 2)
  reply : y ∈ Ioc (0 : ℝ) (1 / 2)
  last : v ∈ Ioc (0 : ℝ) (1 / 2)
  fall : u ≤ x
  drop : v ≤ y

private theorem second_mem (hp : p ∈ Icc (0 : ℝ) 1)
    (hx : x ∈ Ioc (0 : ℝ) (1 / 2)) (hy : y ∈ Ioc (0 : ℝ) (1 / 2)) :
    second p x y ∈ Icc (0 : ℝ) (1 / 4) := by
  have h := mul_nonneg (sub_nonneg.mpr hp.2) hx.1.le
  have k := mul_le_of_le_one_left hx.1.le (sub_le_self _ hp.1)
  unfold second
  constructor
  · exact div_nonneg (mul_nonneg (by linarith only [k,hx.2]) hy.1.le) zero_le_two
  linarith only [mul_nonneg h hy.1.le,hy.2]

private theorem second_chord (h : Trial p q x u y v) (m : Mix s t) :
    s * second p x y + t * second q u v ≤ second (s*p + t*q) (s*x + t*u) (s*y + t*v) := by
  have a := m.prod_le (sub_le_sub_left h.ordered 1) h.fall
  rw [m.complement] at a
  have b := mul_le_mul_of_nonneg_right a (m.interior h.reply h.last).1.le
  have c := m.prod_le (mul_le_mul (sub_le_sub_left h.ordered 1) h.fall
    h.next.1.le (by linarith only [h.ordered,h.unit])) h.drop
  unfold second
  linarith only [b,c]

/-- The entropy of the priority message stays above the chord. -/
theorem Trial.entropy (h : Trial p q x u y v) (m : Mix s t) :
    s * Priority.entropy p x y + t * Priority.entropy q u v ≤
      Priority.entropy (s*p + t*q) (s*x + t*u) (s*y + t*v) := by
  have a := second_mem ⟨h.noise,h.ordered.trans h.unit⟩ h.first h.reply
  have b := second_mem ⟨h.noise.trans h.ordered,h.unit⟩ h.next h.last
  have c := second_mem (m.interval ⟨h.noise,h.ordered.trans h.unit⟩
    ⟨h.noise.trans h.ordered,h.unit⟩) (m.interior h.first h.next) (m.interior h.reply h.last)
  have e := second_chord h m
  let z := s * second p x y + t * second q u v
  let X := (s*x + t*u)/2
  have xh : X ∈ Icc (0 : ℝ) (1 / 4) := by
    have r := m.interior h.first h.next
    unfold X
    constructor <;> linarith only [r.1,r.2]
  have zh : z ∈ Icc (0 : ℝ) (1 / 4) := m.interval a b
  have conc := concaveOn_negMulLog.subset Icc_subset_Ici_self (convex_Icc (0 : ℝ) 1)
  have more := Converse.concentrate conc zh.1
    (show 1-X-z ≤ 1 by linarith only [zh.1,xh.1]) e
    (by linarith only [c.2,zh.2,xh.2])
    (y := 1-X-second (s*p+t*q) (s*x+t*u) (s*y+t*v)) (by unfold z; ring)
  have mix (i j : ℝ) (hi : 0 ≤ i) (hj : 0 ≤ j) :
      s * negMulLog i + t * negMulLog j ≤ negMulLog (s*i+t*j) :=
    concaveOn_negMulLog.2 (mem_Ici.mpr hi) (mem_Ici.mpr hj) m.fst m.snd m.sum
  have left := mix (x/2) (u/2) (half_pos h.first.1).le (half_pos h.next.1).le
  have right := mix _ _ a.1 b.1
  have quiet := mix (1-x/2-second p x y) (1-u/2-second q u v)
    (by linarith only [a.2,h.first.2]) (by linarith only [b.2,h.next.2])
  rw [show s*(1-x/2-second p x y)+t*(1-u/2-second q u v) = 1-X-z by
    unfold X z; linarith only [m.sum]] at quiet
  rw [show s*(x/2)+t*(u/2) = X by unfold X; ring] at left
  unfold Priority.entropy
  unfold X z at *
  linarith only [left,right,quiet,more]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
