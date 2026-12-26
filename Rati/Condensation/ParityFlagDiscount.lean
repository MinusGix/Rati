/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityFlagIncomeMix

/-!
# Excluding a cheap table with a uniform rebate

Charge τ on an announced agreement. For two absent charges the
fund must cover τ directly. Thus the price of an agreement is its
ordinary price less τ. Everything else uses the same three strict
comparisons as for binary flags.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
open Real Set Rati.Learning

open Priority

structure Discount (p θ c K τ : ℝ) (A B : Tariff) (X Y : Bid) (z : ℝ) : Prop where
  rows : Screens p θ K A Y
  cols : Screens p θ K B X
  rowCap : Capacity p A.rate τ Y.mass
  colCap : Capacity p B.rate τ X.mass
  gap : ∃ R S, Income p θ c A.rate τ X (X.mass * Y.mass) R ∧
    Income p θ c B.rate τ Y (Y.mass * X.mass) S ∧ 0 < z + R + S ∧
    Fits K (2*p) X.mass Y.mass X.off Y.off (z + R + S) ∧
    Fits K (2*(1-p)) X.mass Y.mass X.on Y.on (z + R + S + X.mass * Y.mass * τ)

variable {p θ c K τ z : ℝ} {A B : Tariff} {X Y : Bid} {n : Noise}

theorem Discount.left (h : Discount p θ c K τ A B X Y z) : 0 < X.mass := by
  obtain ⟨_,_,a,_⟩ := h.gap
  exact a.pos

theorem Discount.right (h : Discount p θ c K τ A B X Y z) : 0 < Y.mass := by
  obtain ⟨_,_,_,b,_⟩ := h.gap
  exact b.pos

theorem Discount.flip (h : Discount p θ c K τ A B X Y z) : Discount p θ c K τ B A Y X z := by
  obtain ⟨u,v,l,r,e,o,g⟩ := h.gap
  refine ⟨h.cols,h.rows,h.colCap,h.rowCap,v,u,r,l,by linarith only [e],?_,?_⟩ <;>
    unfold Fits at o g ⊢ <;> linarith only [o,g]

private theorem unscaled {x y a b g : ℝ} (hx : 0 < x) (hy : 0 < y)
    (h : Fits K g x y a b z) :
    x*y*(g*(K+log g+a/x+b/y)) < z := by
  unfold Fits at h
  calc
    _ = g*(y*a+x*b+x*y*(K+log g)) := by field_simp; ring
    _ < _ := h

theorem Discount.solved {L D : ℝ} {f : Fund}
    (h : Discount n.p θ c K τ A B X Y z)
    (a : A.Valid θ) (b : B.Valid θ) (lim : c ∈ Icc (1 / 2 : ℝ) 1)
    (cp : n.p ≤ 1 - c) (tc : θ ≤ c) (pos : 0 ≤ τ)
    (base : K + log (2 * (1 - n.p)) + L ≤ A.base + B.base)
    (fund : f.Valid n.p c 0.31 X.mass Y.mass K D τ L)
    (budget : z ≤ information n + D - (1 + A.rate + B.rate) * pinScore n) :
    Solved n θ X.mass Y.mass := by
  intro ht I J S _ _ _ x y s label cheap E sm l r
  let T : Labeling n I J S := ⟨x,y,s,label,
    (h.left.trans_eq l.symm).trans_le (width_size E ht.1),
    (h.right.trans_eq r.symm).trans_le (width_size E.swap ht.1)⟩
  let F : Marked n I J S θ c := ⟨T,h.left.trans_eq l.symm,h.right.trans_eq r.symm⟩
  have fx : F.x = X.mass := l
  have fy : F.y = Y.mass := r
  obtain ⟨u,v,left,right,gap,off,on⟩ := h.gap
  let U := X.side A u
  let V := Y.side B v
  let miss := 2*n.p*(K+log (2*n.p)+U.off+V.off)
  let hit := 2*(1-n.p)*(K+log (2*(1-n.p))+U.on+V.on)
  let cost := max 0 (max miss (hit-τ))
  have col : Intersection n.p K cost τ (2*0+0) τ (L+0) U V := by
    simp only [add_zero,mul_zero]
    have le : hit-τ ≤ cost := le_max_of_le_right (le_max_right _ _)
    have g : hit ≤ cost + τ := sub_le_iff_le_add.mp le
    refine ⟨base,le_max_left _ _,?_,g,by rw [add_zero]; exact g⟩
    rw [add_zero]
    exact le_max_of_le_right (le_max_left _ _)
  have ok : X.mass * Y.mass * cost < z + u + v := by
    have nn := (mul_pos left.pos right.pos).le
    unfold cost
    rw [mul_max_of_nonneg _ _ nn,mul_zero,mul_max_of_nonneg _ _ nn,max_lt_iff,max_lt_iff,
      mul_sub,sub_lt_iff_lt_add]
    exact ⟨gap,unscaled left.pos right.pos off,unscaled left.pos right.pos on⟩
  have hv : Refined n.p θ c 0.31 F.x F.y K D cost τ 0 τ L 0 U V f := by
    rw [fx,fy]
    have xv : X.Valid := ⟨left.pos.le,fun e => (left.pos.ne' e).elim⟩
    have yv : Y.Valid := ⟨right.pos.le,fun e => (right.pos.ne' e).elim⟩
    have h0 : 0 ≤ c := by linarith only [lim.1]
    refine ⟨⟨n.small.le.trans ht.1,ht.2⟩,lim,le_rfl,le_rfl,by simpa using pos,
      to_quiet yv a h.rows,to_quiet xv b h.cols,?_,
      right.rebate ⟨n.pos.le,cp⟩ tc h0 b.1 pos h.colCap,col,fund⟩
    rw [sub_zero,add_zero]
    exact left.rebate ⟨n.pos.le,cp⟩ tc h0 a.1 pos h.rowCap
  have le := F.necessary hv sm (.inr rfl) cheap
  rw [fx,fy,show U.rate = A.rate from rfl,show V.rate = B.rate from rfl,
    show X.mass * U.lower = u from mul_div_cancel₀ _ left.pos.ne',
    show Y.mass * V.lower = v from mul_div_cancel₀ _ right.pos.ne'] at le
  exfalso
  linarith only [le,ok,budget]

end Rati.Condensation.NoisyParity.Masks.Weak.FlagBound
