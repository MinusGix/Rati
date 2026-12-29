/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProductLikelihoodOrder

/-! # Affine experiments have ordered responses

For a mixture of two arbitrary laws the sign of a likelihood
comparison is independent of which two mixture weights are
used to compare the outcomes. No common support is needed.
-/

noncomputable section
namespace Rati.Learning.LikelihoodOrder
open Finset Function

variable {T A R : Type*} [Fintype A] [LinearOrder T]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : T → ProbDist A R} {x y : A}

omit [LinearOrder T] [IsStrictOrderedRing R] in
theorem affine_cross (p q : ProbDist A R) {z : T → R}
    (h : ∀ t a, P t a = (1 - z t) * p a + z t * q a) (u v : T) (x y : A) :
    P u x * P v y - P u y * P v x = (z v - z u) * (p x * q y - p y * q x) := by
  rw [h, h, h, h]
  ring

theorem affine_before (p q : ProbDist A R) {z : T → R}
    (h : ∀ t a, P t a = (1 - z t) * p a + z t * q a)
    (hz : StrictMono z) {u v : T} (hu : u < v) :
    P u y * P v x < P u x * P v y ↔ p y * q x < p x * q y := by
  rw [← sub_pos, affine_cross p q h, mul_pos_iff_of_pos_left (sub_pos.mpr (hz hu)), sub_pos]

theorem affine_ordered (p q : ProbDist A R) {z : T → R}
    (h : ∀ t a, P t a = (1 - z t) * p a + z t * q a)
    (hz : StrictMono z) : Ordered P :=
  ordered_of_cross fun _ _ huv _ _ hh _ _ hw =>
    (affine_before p q h hz hw).mpr ((affine_before p q h hz huv).mp hh)

end Rati.Learning.LikelihoodOrder
