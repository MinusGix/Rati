/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityBinaryMarked
import Rati.Condensation.ParityBinaryWeighted

/-!
# The cost of marking both bits on the same face

When both flags ignore the bits, each unmarked report meets the
opposite flag with probability x. These singletons alone already
rule out meeting the diagonal value.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Masks.Binary
open Real Set Weak Weak.FlagBound Rati.Learning

namespace Channel

variable {n : Noise} {I J S : Type} [Fintype I] [Fintype J] [Fintype S]
  {T : Channel n I J S} {x K α β : ℝ} {i : I} {j : J} {f : Bool}

open Tangent Priority.Diagonal

theorem Square.flat_cost (e : T.Square x) (r : T.swap.Double (x / 2)) :
    T.quietCost = flat x := by
  have d (i) : T.chance i = x := (Double.flat r rfl i).trans e.right
  simp only [quietCost,d,ProbDist.expect_mul_const,ProbDist.expect_sub,ProbDist.expect_const]
  rw [flat]
  exact congrArg (fun t => (1-t) * binEntropy x) e.left

private theorem flat_marked (e : T.Square x) (h : Terms n x)
    (k : K = T.slope) :
    T.Marked (1 / 2) (offer n true K x (splitRate n x) (splitRate n x)) 0 := by
  have m := (e.slope_bounds h.toWindow).1.trans_eq k.symm
  exact basic T ⟨n.small.le,by linarith [n.small]⟩ h.split_pos.le (h.corners m)

theorem Square.no_double (e : T.Square x) (h : Terms n x) (high : crossing.p ≤ n.p)
    (w : T.Under (value n)) (l : T.Double (x / 2)) (r : T.swap.Double (x / 2)) : False := by
  have u : Enough (2 * (1 - n.p)) (x * scale true (2 * (1 - n.p)))
      (splitRate n x + splitRate n x) := by
    simpa only [scale,↓reduceIte,mul_one,two_mul] using h.double
  have z := e.weighted h.toWindow w (Double.pure r) (Double.pure l)
    h.split_pos.le h.split_pos.le u (flat_marked e h rfl) (flat_marked e.flip h T.slope_swap.symm)
  rw [e.flat_cost r,e.flip.flat_cost l] at z
  linarith only [z,T.room_nn,e.deviation_nn w.rare,w.joint,
    no_flat high h.narrow h.split_pos h.half_balance]

end Channel

end Rati.Condensation.NoisyParity.Masks.Binary
