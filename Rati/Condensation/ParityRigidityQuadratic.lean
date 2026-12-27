/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DivergenceQuadratic
import Rati.Condensation.ParityRigidityMargin

/-!
# Marginal versus joint quadratic errors at a spike

An explicit sum of two squares gives the sharp factor one plus
the correlation. The two small off-diagonal cells are symmetric.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Words.Rigidity
open Real Set TwoReader Masks Rati.Learning Law Law.Local Words.Order

open Relative

variable (p : Noise) {q : State → ℝ} {i : Bool}

private theorem four_cell (u v z d : ℝ) (a : u + v + z + d = 0) :
    (u+z)^2/(1-p.p) + (v+d)^2/p.p + ((u+d)^2/(1-p.p) + (v+z)^2/p.p) ≤
      ratio p * (u^2/(1-3*p.p/2) + v^2/(p.p/2) + z^2/(p.p/2) + d^2/(p.p/2)) := by
  have l : 0 < 1-p.p := by linarith only [p.small]
  have j : 0 < 1-2*p.p := by linarith only [p.small]
  have k : 0 < 2-3*p.p := by linarith only [p.small]
  have e : 0 < 1-3*p.p/2 := by linarith only [p.small]
  have t := p.pos
  rw [← sub_nonneg]
  apply nonneg_of_mul_nonneg_right _ (mul_pos t l)
  let s := (1-2*p.p)*(z-d)^2 + 2*((1-2*p.p)*v - (1-p.p)*(z+d))^2/(2-3*p.p)
  have y : 0 ≤ s := by unfold s; positivity
  refine y.trans_eq ?_
  rw [show u = -v-z-d by linarith only [a],ratio]
  unfold s
  have : 2-p.p*3 ≠ 0 := by linarith only [k]
  field_simp
  ring

theorem side_mass (i j : Bool) (b : Bool) :
    Weighted.mass (raised p b).p.prob (read i) j = side p b j := by
  rw [Weighted.mass_eq (ρ := raised p b) (e := id) (raised p b).push_id]
  exact raised_side p b i j

theorem side_pos (b j : Bool) : 0 < side p b j := by
  unfold side
  split
  · linarith only [p.small]
  exact p.pos

theorem side_sum (b : Bool) : ∑ j, side p b j = 1 := by
  cases b <;> simp [side]

theorem marginals (b : Bool) (e : ∑ x, q x = 1) :
    chi (Weighted.mass q (read false)) (side p b) +
      chi (Weighted.mass q (read true)) (side p b) ≤ ratio p * chi q (raised p b).p.prob := by
  let u := q (b,b) - (1-3*p.p/2)
  let v := q (!b,!b) - p.p/2
  let z := q (b,!b) - p.p/2
  let d := q (!b,b) - p.p/2
  have a : u+v+z+d = 0 := by
    simp only [Fintype.sum_prod_type,Fintype.sum_bool] at e
    cases b <;> simp only [u,v,z,d,Bool.not_false,Bool.not_true] <;> linarith only [e]
  refine le_trans (le_of_eq ?_) ((four_cell p u v z d a).trans_eq ?_)
  · cases b <;> simp [chi,Weighted.mass,read,Fintype.sum_prod_type,side,u,v,z,d] <;> ring
  apply congrArg (ratio p * ·)
  cases b <;> simp [chi,raised,spike,Fintype.sum_prod_type,u,v,z,d] <;> ring

end Rati.Condensation.NoisyParity.Words.Rigidity
