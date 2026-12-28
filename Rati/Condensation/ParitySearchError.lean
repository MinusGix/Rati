/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParitySearchReading

/-!
# Rounding both comparisons

Each measured singleton and the gate are accurate to one unit, and
the joint price to five. Taking the smaller of the gate and the
joint preserves the larger error bound.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Priority.Search
open Real Set Rati.Condensation.Bracket

open Refinement

/-- Accuracy of the four rational prices, in nats. -/
structure Accurate (n : Noise) (b : ℕ) (x y : ℚ) (c : Prices) : Prop where
  a : |(c.gate : ℝ) - gate n| ≤ unitError b
  f : |(c.first : ℝ) - side n.p x| ≤ unitError b
  g : |(c.other : ℝ) - left n.p x y| ≤ unitError b
  j : |(c.joint : ℝ) - joint n.p x y| ≤ 5 * unitError b

variable {n : Noise} {b : ℕ} {p x y : ℚ} {c : Prices}

theorem Accurate.cap (h : Accurate n b x y c) :
    |(c.cap : ℝ) - capped n x y| ≤ 5 * unitError b := by
  have a := abs_le.mp h.a
  have j := abs_le.mp h.j
  rw [Prices.cap,capped,Rat.cast_min,abs_le]
  constructor
  · rw [le_sub_iff_add_le,le_min_iff]
    constructor
    · linarith only [a.1,min_le_left (gate n) (joint n.p x y),unitError_pos b]
    linarith only [j.1,min_le_right (gate n) (joint n.p x y)]
  rw [sub_le_iff_le_add, ← min_add_add_left]
  exact min_le_min (by linarith only [a.2,unitError_pos b]) (by linarith only [j.2])

theorem prices_error (b : ℕ) (sample : n.p = p)
    (hx : x ∈ Icc (0 : ℚ) (1 / 6)) (hy : y ∈ Icc (0 : ℚ) (1 / 6)) :
    Accurate n b x y (prices b p x y) := by
  have hp := Ioo_subset_Icc_self (Trial.noise_mem sample)
  have x' : x ∈ Icc (0 : ℚ) 1 := ⟨hx.1,hx.2.trans (by norm_num)⟩
  have y' : y ∈ Icc (0 : ℚ) 1 := ⟨hy.1,hy.2.trans (by norm_num)⟩
  have a := binaryBits_error b hp
  have f := single_error b hp (show (0:ℚ) ∈ Icc 0 1 by norm_num) x'
  rw [Rat.cast_zero,left_zero] at f
  have g := single_error b hp x' y'
  have m := message_error b hp x' y'
  have l := logBits_error b (show (0 : ℚ) < 2 by norm_num)
  rw [Rat.cast_ofNat] at l
  rw [prices_eq]
  constructor <;> simp only [gate,sample,joint,Rat.cast_div,Rat.cast_ofNat,
    Rat.cast_add,Rat.cast_sub]
  · rw [abs_le] at a ⊢
    constructor <;> linarith only [a.1,a.2,unitError_pos b]
  · exact f
  · exact g
  rw [abs_le] at a f g m l ⊢
  constructor <;> linarith only [a.1,a.2,f.1,f.2,g.1,g.2,m.1,m.2,l.1,l.2]

theorem tests_error (b : ℕ) (sample : n.p = p)
    (hx : x ∈ Icc (0 : ℚ) (1 / 6)) (hy : y ∈ Icc (0 : ℚ) (1 / 6)) :
    let v := rhs b ⟨p,x,y⟩
    |(testFirst v : ℝ) - earlier n x y| ≤ 8 * unitError b ∧
      |(testOther v : ℝ) - later n x y| ≤ 8 * unitError b := by
  have h := prices_error b sample hx hy
  have t := tests_eq b p x y
  have k := abs_le.mp h.cap
  have f := abs_le.mp h.f
  have g := abs_le.mp h.g
  dsimp only
  rw [t.1,t.2,earlier,later,Rat.cast_sub,Rat.cast_sub,abs_le,abs_le]
  constructor
  · constructor <;> linarith only [f.1,f.2,k.1,k.2,unitError_pos b]
  constructor <;> linarith only [g.1,g.2,k.1,k.2,unitError_pos b]

end Rati.Condensation.NoisyParity.Masks.Priority.Search
