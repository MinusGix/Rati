/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryFlatCost
import Rati.Condensation.ParityBinarySingleCost
import Rati.Condensation.ParityBinaryStationary
import Rati.Condensation.ParityBinaryCoverage
import Rati.Condensation.ParityFlagEquality

/-!
# Equality in the common binary comparison

At the diagonal budget, each reader marks a single report. Every
cell in their union announces something and every other cell stays
silent. The budget also leaves no joint remainder for the nonsilent
labels.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

open Tangent Priority.Diagonal

/-- The two lines, the support of the nonsilent labels and the costs
at equality. -/
structure Tight (T : Channel n I J S) (x : ℝ) (i : I) (j : J) : Prop where
  left : T.Single x i
  right : T.swap.Single x j
  support : T.d = T.kept.d
  room : T.room = 0
  joint : T.joint = value n

private theorem full (a : T.line i T.z = 0) (j : J) : T.d (i,j) = 1 := by
  have m : 0 < T.grid.cond i j := mul_pos (T.y.marginal.pos j) (T.grid.ratio_pos _)
  have b := nonpos_of_mul_nonpos_right ((T.at_cell i j T.z).trans_eq a) m
  rw [d,b.antisymm ((T.law (i,j)).nonneg T.z),sub_zero]

private theorem support_eq (l : T.Single x i) (r : T.swap.Single x j)
    (a : T.line i T.z = 0) (b : T.swap.line j T.z = 0) (m : T.mass = T.kept.mass) :
    T.d = T.kept.d := by
  have k (w : I × J) : T.kept.d w ≤ T.d w := by
    change T.tag w.1 + T.swap.tag w.2 - T.tag w.1 * T.swap.tag w.2 ≤ _
    obtain ⟨u,v⟩ := w
    change T.tag u + T.swap.tag v - T.tag u * T.swap.tag v ≤ T.d (u,v)
    by_cases p : u = i
    · subst u
      rw [full a,show T.tag i = 1 from ite_eq_left l.active]
      linarith
    rw [show T.tag u = 0 from ite_eq_right (p ∘ (l.only u).mp)]
    by_cases q : v = j
    · subst v
      have g : T.d (u,j) = 1 := full (T := T.swap) b u
      rw [g,show T.swap.tag j = 1 from ite_eq_left r.active]
      norm_num
    rw [show T.swap.tag v = 0 from ite_eq_right (q ∘ (r.only v).mp)]
    simpa using (T.d_mem (u,v)).1
  have h : T.P.expect T.d ≤ T.P.expect T.kept.d := T.mean_d.trans_le m.le
  exact funext fun w => (expect_tight T.P k h ((Axis.table n T.x T.y).pos w)).symm

theorem Square.tight (e : T.Square x) (h : Terms n x) (high : crossing.p ≤ n.p)
    (w : T.Under (value n)) (l : T.Single x i) (r : T.swap.Single x j)
    (a : T.line i T.z ≤ 0.06) (b : T.swap.line j T.z ≤ 0.06) (m : T.mass ≤ 0.155) :
    2 * x = bias n ∧ T.Tight x i j := by
  have c := e.single_cost h w l r a b m
  have u := T.room_nn
  have v := e.deviation_nn w.rare
  have y := (T.line i).nonneg T.z
  have z := (T.swap.line j).nonneg T.z
  have ys := mul_nonneg e.pos.le y
  have zs := mul_nonneg e.pos.le z
  have p := pin high h.narrow h.whole_pos h.balance
    (by linarith only [c,w.joint,u,v,ys,zs])
  rw [p,side_bias,joint_bias n high] at c
  have k : x * T.line i T.z ≤ 0 := by linarith only [c,w.joint,u,v,zs]
  have t : x * T.swap.line j T.z ≤ 0 := by linarith only [c,w.joint,u,v,ys]
  have d : T.mass = T.kept.mass := by
    by_contra ne
    linarith only [c,w.joint,u,e.deviation_pos w.rare ne,ys,zs]
  exact ⟨p,l,r,support_eq l r ((nonpos_of_mul_nonpos_right k e.pos).antisymm y)
      ((nonpos_of_mul_nonpos_right t e.pos).antisymm z) d,
    u.antisymm' (by linarith only [c,w.joint,v,ys,zs]),
    w.joint.antisymm (by linarith only [c,u,v,ys,zs])⟩

theorem Located.tight {μ : Law Bool} (p : T.Located μ) (high : crossing.p ≤ n.p)
    (range : n.p ∈ Icc (0.16 : ℝ) 0.3) (w : T.Under (value n)) :
    (∃ b, μ.p b = bias n) ∧ ∃ i j, T.Tight (bias n / 2) i j := by
  obtain ⟨x,hx,g⟩ := p
  have h := Mesh.rates (n := n) (x := x) ⟨range,hx⟩
  rcases g with ⟨⟨b,hb⟩,i,j,l,r,u,v,m⟩|⟨l,r⟩
  · have e : T.Square x := ⟨l.width,r.width,hx⟩
    obtain ⟨a,c⟩ := e.tight h high w l r u v m
    exact ⟨⟨b,hb.trans a⟩,i,j,by rwa [← a,mul_div_cancel_left₀ _ two_ne_zero]⟩
  have e : T.Square x := ⟨l.width.trans (by ring),r.width.trans (by ring),hx⟩
  exact (e.no_double h high w l r).elim

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
