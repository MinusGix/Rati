/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryRectangle
import Rati.Condensation.ParityBinaryAllowance

/-!
# Pricing the whole rectangle from one scalar test

The silent mass determines the tangent used on the joint cost.
Its possible variation does not enter the test for the base rates.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

open Tangent

variable {r s a b v : ℝ}

theorem Square.slope_bounds (e : T.Square x) (h : Window n x) :
    T.slope ∈ Icc (1 + log (1 - 2 * x)) (1 - 2 * x) := by
  refine ⟨add_le_add le_rfl (log_le_log (by linarith only [e.range.2])
    (sub_le_sub_left e.mass.2 _)),?_⟩
  have m : 1.86 * x ≤ T.kept.mass := by
    have a : x * (2 * (1-n.p)) ≤ 0.14 := (h.cell false
      (g := 2*(1-n.p)) ⟨by linarith [n.small],le_rfl⟩).2
    linarith only [e.mass.1,mul_le_mul_of_nonneg_left a e.pos.le]
  have u := mul_le_mul m m (by linarith [e.pos]) (by linarith [e.pos])
  have d := Contact.rem_lower (show 0 ≤ T.kept.mass by linarith only [m,e.pos])
    (by linarith only [e.silent])
  unfold Contact.rem at d
  unfold slope
  linarith only [u,d,e.mass.1,mul_le_mul_of_nonneg_right h.density.2 (sq_nonneg x),sq_nonneg x]

theorem ratio_range (T : Channel n I J S) (w : I × J) :
    T.grid.ratio w ∈ Icc (2 * n.p) (2 * (1 - n.p)) := by
  have t := T.grid.ratio_mem w
  unfold corr at t
  constructor <;> linarith only [t.1,t.2]

theorem credit_offer (T : Channel n I J S) (f : Bool) (K x r s : ℝ) (w : I × J) :
    T.credit (offer n f K x r s) w = rebate f K x s (T.grid.ratio w) := by
  by_cases e : T.x.bit w.1 = T.y.bit w.2 <;>
    simp [credit,offer,RareEvent.ratio,grid,cell,e] <;> congr 1 <;> ring

theorem Pure.paid (l : T.Pure x f) (h : Window n x) (K r s : ℝ) :
    T.Exact K (offer n f K x r s) (offer n f K x s r) := by
  refine ⟨rfl,?_⟩
  intro i j hj
  rw [l.2 i j hj,credit_offer]
  exact pay (h.cell f (T.ratio_range (i,j))).1

theorem Square.weighted (e : T.Square x) (h : Window n x) (w : T.Under v)
    (l : T.Pure x f) (t : T.swap.Pure x f) (hr : 0 ≤ r) (hs : 0 ≤ s)
    (test : Enough (2 * (1 - n.p)) (x * scale f (2 * (1 - n.p))) (r + s))
    (left : T.Marked (1 / 2) (offer n f T.slope x r s) a)
    (right : T.swap.Marked (1 / 2) (offer n f T.slope x s r) b) :
    Priority.joint n.p (2 * x) (2 * x) + r * T.quietCost + s * T.swap.quietCost +
      T.room + T.deviation - x * a - x * b ≤ T.joint + (r + s) * v := by
  have k := (e.slope_bounds h).2
  have d := e.compare rfl (l.paid h _ r s) (t.paid h _ s r) l t
    (h.screens f _ s hr) (h.screens f _ r hs) (h.base k test)
    (fun u => by
      rw [credit_offer,credit_offer]
      exact h.overlap f hr hs (by linarith only [k,e.pos]) (T.ratio_range u)) left right
  apply d.trans
  change T.joint + r*T.cost + s*T.swap.cost ≤ _
  linarith only [mul_le_mul_of_nonneg_left w.left hr,mul_le_mul_of_nonneg_left w.right hs]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
