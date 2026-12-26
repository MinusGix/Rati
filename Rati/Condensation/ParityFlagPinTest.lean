/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagPinRange

/-!
# Checking the endpoints of the pinned-width interval

The proposed trial can be any pair of rational biases. Even a trial
on the wrong side of the optimizer transition gives a valid lower bound
once the minimum with the AND cost is taken.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
open Real Set Rati.Learning

open Rati.Condensation.Bracket

open Priority Fast

variable {p q x y u v t r : ℚ} {n : Noise}

def follow (p x y : ℚ) :=
  (binaryLog (p*y) + point (1-x) * binaryLog ((1-p)*y)) / 2

def excessCost (p x y : ℚ) :=
  let z := Check.reply p x y
  let msg := atomLog (x/2) + atomLog z + atomLog (1-x/2-z)
  logs 2 - binaryLog p + follow p x y + follow p 0 x - msg

private theorem inside (hp : p ∈ Ioo (0 : ℚ) 1) (hy : y ∈ Ioo (0 : ℚ) 1) :
    p*y ∈ Ioo (0 : ℚ) 1 :=
  ⟨mul_pos hp.1 hy.1,(mul_lt_of_lt_one_left hy.1 hp.2).trans hy.2⟩

theorem follow_spec (hp : p ∈ Ioo (0 : ℚ) 1) (hy : y ∈ Ioo (0 : ℚ) 1) :
    Bound (follow p x y) (Priority.left p x y) := by
  have a : Bound (binaryLog (p*y)) (binEntropy ((p*y:ℚ):ℝ)) := bit_spec (inside hp hy)
  have b : Bound (binaryLog ((1-p)*y)) (binEntropy (((1-p)*y:ℚ):ℝ)) :=
    bit_spec (inside (one_sub_mem hp) hy)
  have c := (a.add ((exact_point (1-x)).mul b)).half
  push_cast at c
  exact c

theorem single_spec (hp : p ∈ Ioo (0 : ℚ) 1) (hx : x ∈ Ioo (0 : ℚ) 1) :
    Bound (follow p 0 x) (side p x) := by
  simpa only [Rat.cast_zero,left_zero] using follow_spec (x := 0) hp hx

theorem excessCost_spec (hp : p ∈ Ioo (0 : ℚ) 1) (hx : x ∈ Ioo (0 : ℚ) 1)
    (hy : y ∈ Ioo (0 : ℚ) 1) (rep : 0 < Check.reply p x y)
    (last : 0 < 1 - x / 2 - Check.reply p x y) :
    Bound (excessCost p x y) (joint p x y) := by
  have l : Bound (logs 2) (log 2) := by
    simpa only [Bound,Rat.cast_ofNat] using logs_spec (show (0:ℚ) < 2 by decide +kernel)
  have a : Bound (binaryLog p) (binEntropy p) := bit_spec hp
  have b := ((l.sub a).add (follow_spec (x := x) hp hy)).add (single_spec hp hx)
  have part {z : ℚ} (hz : 0 < z) : Bound (atomLog z) (negMulLog z) := part_spec hz
  have m := ((part (half_pos hx.1)).add (part rep)).add (part last)
  unfold Check.reply at m
  push_cast at m
  exact b.sub m

def trial (p q x y u v t r : ℚ) :=
  let a := (follow q 0 (2*u)).hi
  let b := (follow p 0 (2*v)).lo
  decide (0 < p ∧ p ≤ q ∧ q < 1/2 ∧ 0 < u ∧ u ≤ v ∧ v ≤ 1/4) &&
    decide (0 < x ∧ x < 1 ∧ 0 < y ∧ y < 1 ∧
      0 < Check.reply q x y ∧ 0 < 1-x/2-Check.reply q x y) &&
    decide (a ≤ (binaryLog p).lo/2 ∧ a ≤ (follow q x y).lo ∧
      a ≤ (follow q 0 x).lo ∧ a ≤ (excessCost q x y).lo ∧ t ≤ b ∧ r ≤ b)

structure PinnedWidth (p q u v : ℚ) : Prop where
  domain : Half ⟨p,q⟩
  size : Thin ⟨u,v⟩
  pin : ∀ n : Noise, Bound ⟨p,q⟩ n.p → Bound ⟨u,v⟩ (pinMass n)

theorem trial_ok {a b : ℝ} (band : Band p q t r a b) (test : trial p q x y u v t r) :
    PinnedWidth p q u v := by
  simp only [trial,Bool.and_eq_true,decide_eq_true_eq] at test
  obtain ⟨⟨⟨l,h,k,i,j,d⟩,⟨xl,xh,yl,yh,rep,last⟩⟩,⟨f,g,o,z,e,w⟩⟩ := test
  refine ⟨⟨l,k.le⟩,⟨i,d⟩,?_⟩
  intro n hn
  have hp : p ∈ Ioo (0:ℚ) 1 := ⟨l,by linarith⟩
  have hq : q ∈ Ioo (0:ℚ) 1 := ⟨l.trans_le h,by linarith⟩
  have hu : 2*u ∈ Ioo (0:ℚ) 1 := ⟨by linarith,by linarith⟩
  have hv : 2*v ∈ Ioo (0:ℚ) 1 := ⟨by linarith,by linarith⟩
  have hx : x ∈ Ioo (0:ℚ) 1 := ⟨xl,xh⟩
  have hy : y ∈ Ioo (0:ℚ) 1 := ⟨yl,yh⟩
  have small : (q:ℝ) < 1/2 := by simpa using (Rat.cast_lt (K := ℝ)).mpr k
  let L : Noise := ⟨p,Rat.cast_pos.mpr l,lt_of_le_of_lt (Rat.cast_le.mpr h) small⟩
  let M : Noise := ⟨q,Rat.cast_pos.mpr hq.1,small⟩
  have cast {z : ℚ} (b : z ∈ Ioo (0:ℚ) 1) : (z:ℝ) ∈ Icc (0:ℝ) 1 :=
    ⟨(Rat.cast_pos.mpr b.1).le,by exact_mod_cast b.2.le⟩
  have down := (single_spec hq hu).2
  have up := (single_spec hp hv).1
  have slo := (Rat.cast_le (K := ℝ)).mpr f
  have pay := (bit_spec hp).1
  have low := trial_floor (l := L) (m := M) (n := n) hn.1 hn.2 (cast hx) (cast hy)
    (w := ((follow q 0 (2*u)).hi:ℝ))
    (by change _ ≤ binEntropy (p:ℝ) / 2; push_cast at slo; linarith only [slo,pay])
    ((Rat.cast_le.mpr g).trans (follow_spec hq hy).1)
    ((Rat.cast_le.mpr o).trans (single_spec hq hx).1)
    ((Rat.cast_le.mpr z).trans (excessCost_spec hq hx hy rep last).1)
  have high := band_ceiling band (n := n) hn ((Rat.cast_le.mpr e).trans up)
    ((Rat.cast_le.mpr w).trans up)
  have a₀ := cast hu
  have b₀ := cast hv
  push_cast at down high a₀ b₀
  exact pin_between (l := L) (m := M) hn.1 hn.2 a₀ b₀ (down.trans low) high

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound.Interval
