/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/

module

public import Rati.Math.TentSecant
import Mathlib.Tactic.Linarith

/-!
# Chords of the difference of two concave curves

Both curves lie between zero and the tent min(x,r-x).
On the central interval the gap is at most B. At distance
h outside it the gap can be as large as (1 + 2h) B.
-/

@[expose] public section
noncomputable section
namespace Rati.Math.Tent
open Set

/-- Nonnegative concave profile bounded by the tent. The chord
form of concavity works at coincident points and at the ends. -/
structure Profile (r : ℝ) (f : ℝ → ℝ) : Prop where
  bounds : ∀ x ∈ Icc 0 r, f x ∈ Icc 0 (min x (r - x))
  chord : ∀ {x t z}, 0 ≤ x → x ≤ t → t ≤ z → z ≤ r →
    (z - t) * f x + (t - x) * f z ≤ (z - x) * f t

def weight (a r x : ℝ) :=
  max 1 (max (1 + 2 * (a - x)) (1 + 2 * (a - (r - x))))

def Bound (a r B : ℝ) (f g : ℝ → ℝ) :=
  ∀ t ∈ Icc 0 r, f t - g t ≤ weight a r t * B

def reflect (r : ℝ) (f : ℝ → ℝ) (x : ℝ) := f (r - x)

variable {a B x z r p : ℝ} {f g : ℝ → ℝ}

theorem mirror (h : x ∈ Icc 0 r) : r - x ∈ Icc 0 r :=
  ⟨sub_nonneg.mpr h.2,sub_le_self _ h.1⟩

theorem Profile.flip (h : Profile r f) : Profile r (reflect r f) := by
  refine ⟨fun x a => ?_,fun {x t z} l u v b => ?_⟩
  · simpa only [reflect,sub_sub_cancel,min_comm] using h.bounds _ (mirror a)
  have e := h.chord (sub_nonneg.mpr b) (sub_le_sub_left v r) (sub_le_sub_left u r)
    (sub_le_self r l)
  unfold reflect
  linarith only [e]

theorem Bound.flip (h : Bound a r B f g) : Bound a r B (reflect r f) (reflect r g) := by
  intro x b
  simpa only [reflect,weight,sub_sub_cancel,max_comm] using h _ (mirror b)

theorem Bound.middle (h : Bound a r B f g) (ha : 0 ≤ a) (l : a ≤ x) (m : x ≤ r - a) :
    f x - g x ≤ B := by
  have e : weight a r x = 1 :=
    max_eq_left (max_le (by linarith only [l]) (by linarith only [m]))
  simpa only [e,one_mul] using h x ⟨ha.trans l,m.trans (sub_le_self _ ha)⟩

theorem limits (ha : 0 < a) (hr : 2 * a ≤ r)
    (hx : 0 ≤ x) (xa : x < a) (az : a ≤ z) (hz : z ≤ r)
    (F : Profile r f) (G : Profile r g) (h : Bound a r B f g)
    (hp : (z - x) * p = z * f x - x * f z) :
    Limits a B x p (f x - g x - B) := by
  constructor
  · have w : weight a r x = 1 + 2 * (a - x) := by
      rw [weight,max_eq_left (by linarith only [xa,hr] :
        1 + 2 * (a - (r - x)) ≤ 1 + 2 * (a - x))]
      exact max_eq_right (by linarith only [xa])
    have c := h x ⟨hx,xa.le.trans (az.trans hz)⟩
    rw [w] at c
    linarith only [c]
  have s := h.middle ha.le le_rfl (by linarith only [hr] : a ≤ r - a)
  have b := F.chord hx xa.le az hz
  have t := G.chord le_rfl hx xa.le (az.trans hz)
  have j : x * g a ≤ a * g x := by
    linarith only [t,mul_nonneg (sub_nonneg.mpr xa.le)
      (G.bounds 0 ⟨le_rfl,ha.le.trans (az.trans hz)⟩).1]
  have k : x * f a ≤ x * B + a * g x := by
    linarith only [j,mul_le_mul_of_nonneg_left s hx]
  apply le_of_mul_le_mul_left _ (sub_pos.mpr (xa.trans_le az))
  linarith only [mul_le_mul_of_nonneg_left k (sub_nonneg.mpr (xa.le.trans az)),
    mul_le_mul_of_nonneg_left b hx,congrArg ((a - x) * ·) hp]

end Rati.Math.Tent
