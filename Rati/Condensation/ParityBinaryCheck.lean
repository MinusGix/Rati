/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryPattern

/-!
# Verification of an interval of binary mask biases
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Bound

/-- All marks use the same minority atom. The overlap price therefore
contributes a nonpositive quadratic term in its half mass x. -/
def surplus {R : Type} [CommRing R] (d l u x : R) := d + x*l - x*x*u

private theorem inside {d l u x i j : ℝ} (pos : 0 ≤ u) (hx : x ∈ Icc i j)
    (a : 0 < surplus d l u i) (b : 0 < surplus d l u j) :
    0 < surplus d l u x := by
  obtain ⟨v,w,m,h⟩ := mix_exists hx
  have c := mul_nonneg (mul_nonneg (sub_nonneg.mpr hx.1) (sub_nonneg.mpr hx.2)) pos
  have f : surplus d l u x =
      v * surplus d l u i + w * surplus d l u j + (x - i) * (j - x) * u := by
    unfold surplus
    linear_combination (l - (i + j)*u) * h + (-i*j*u - d) * m.sum
  rw [f]
  have e := m.strict a b
  rw [m.same] at e
  exact add_pos_of_pos_of_nonneg e c

def Offer.net (o : Offer) (c : Check.Slice) (s : Pattern) :=
  surplus (credit c (o.A.rate + o.B.rate) + o.D s)
    (factor s.bothX * o.A.lower + factor s.bothY * o.B.lower)
    (factor s.bothX * factor s.bothY * o.overlap c s)

def check (c : Check.Slice) (s : Pattern) (i j : ℚ) (o : Offer) : Bool :=
  o.ok c s && line c s.left o.A && line c s.right o.B &&
    quiet c s.bothY o.A o.B o.K (j * factor s.bothY) &&
    quiet c s.bothX o.B o.A o.K (j * factor s.bothX) &&
    decide (0 < o.net c s i) && decide (0 < o.net c s j)

variable {c : Check.Slice} {s : Pattern} {i j : ℚ} {o : Offer}

theorem sound (ok : check c s i j o) : ExcludesAt c s i j := by
  intro n budget h I J S _ _ _ T x a b w hx t
  simp only [check,Bool.and_eq_true,decide_eq_true_eq] at ok
  obtain ⟨⟨⟨⟨⟨⟨v,l⟩,r⟩,p⟩,q⟩,f⟩,g⟩ := ok
  obtain ⟨d,base⟩ := Offer.pay h w t v
  have left := quiet_ok h (w := T.swap.width (1/2))
    ⟨T.swap.width_nn _,by rw [t.cols,Rat.cast_mul]
                          exact mul_le_mul_of_nonneg_right hx.2 (factor_nn _)⟩ p
  have right := quiet_ok h (w := T.width (1/2))
    ⟨T.width_nn _,by rw [t.rows,Rat.cast_mul]
                     exact mul_le_mul_of_nonneg_right hx.2 (factor_nn _)⟩ q
  have u := w.required (by norm_num) t.rows_flat t.cols_flat left (line_ok h t.left l) right
    (line_ok h t.right r) base d t.subsidy
  have z := Offer.area (o := o) h t
  have e := (Rat.cast_pos (K := ℝ)).mpr f
  have k := (Rat.cast_pos (K := ℝ)).mpr g
  unfold Offer.net surplus at e k
  push_cast at e k
  have m := inside (mul_nonneg (mul_nonneg (factor_nn s.bothX) (factor_nn s.bothY))
    (o.nonneg c s)) hx (d := (credit c (o.A.rate + o.B.rate) : ℝ) + o.D s)
    (l := (factor s.bothX:ℝ)*o.A.lower + (factor s.bothY:ℝ)*o.B.lower) e k
  have bgt := h.budget (o.A.rate + o.B.rate)
    (add_nonneg (Rat.cast_nonneg.mp left.rate) (Rat.cast_nonneg.mp right.rate))
  rw [Rat.cast_add] at bgt
  rw [t.rows,t.cols] at u z
  simp only [Prices.real] at u bgt z
  unfold surplus at m
  linarith only [m,u,z,bgt]

/-- A subdivision may be checked in short segments without a deep
single reduction of the full certificate. -/
inductive Tree
  | cell (o : Offer)
  | cut (m : ℚ) (left right : Tree)

def Tree.valid (c : Check.Slice) (s : Pattern) (i j : ℚ) : Tree → Bool
  | .cell o => check c s i j o
  | .cut m l r => l.valid c s i m && r.valid c s m j

theorem Tree.excludesAt (tree : Tree) (ok : tree.valid c s i j) : ExcludesAt c s i j := by
  induction tree generalizing i j with
  | cell o => exact sound (o := o) ok
  | cut m l r a b =>
    simp only [Tree.valid,Bool.and_eq_true] at ok
    exact ExcludesAt.join (a ok.1) (b ok.2)

theorem Tree.excludes (tree : Tree) (ok : tree.valid initial s i j) : Excludes s i j := by
  exact fun h => tree.excludesAt ok h.initial

end Bound

end Rati.Condensation.NoisyParity.Masks.Binary
