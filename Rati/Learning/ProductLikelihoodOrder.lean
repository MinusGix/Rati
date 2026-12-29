/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.LikelihoodOrder
import Rati.Learning.FiniteSample

/-! # Likelihood comparisons survive independent replication

A strict comparison in a single coordinate gives a strict
comparison for the full record with the other entries fixed.
Only these comparisons are needed to order expectations.
-/

noncomputable section
namespace Rati.Learning.LikelihoodOrder
open Finset Function

variable {T A R : Type*} [Fintype A] [LinearOrder T]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    {P : T → ProbDist A R} {x y : A}
variable {I : Type*} [Fintype I] [DecidableEq I] {Y : I → Type*} [∀ i, Fintype (Y i)]
    {Q : ∀ i, T → ProbDist (Y i) R}

theorem before_update (h : ∀ i t a, 0 < Q i t a) (i : I) (x : ∀ j, Y j)
    {y z : Y i} (hy : Before (Q i) y z) :
    Before (fun t => ProbDist.pi (fun j => Q j t)) (update x i y) (update x i z) := by
  let g (t : T) := ∏ j ∈ univ.erase i, Q j t (x j)
  have hg (t : T) : 0 < g t := prod_pos fun j _ => h j _ _
  have he (t : T) (a : Y i) :
      ProbDist.pi (fun j => Q j t) (update x i a) = Q i t a * g t := by
    simpa only [update_eq_self] using ProbDist.pi_update (fun j => Q j t) i (Q i t) x a
  intro u v hu
  dsimp only
  rw [he, he, he, he, mul_mul_mul_comm, mul_mul_mul_comm (Q i u y)]
  exact mul_lt_mul_of_pos_right (hy u v hu) (mul_pos (hg u) (hg v))

theorem Ordered.pi (h : ∀ i, Ordered (Q i)) (hp : ∀ i t a, 0 < Q i t a) :
    Ordered (fun t => ProbDist.pi (fun j => Q j t)) := by
  intro f hf u v huv
  exact ProbDist.expect_pi_mono (fun i => Q i u) (fun i => Q i v) f fun i x =>
    h i (fun a => f (update x i a)) (fun _ _ he => hf _ _ (before_update hp i x he)) huv

theorem Ordered.iid (h : Ordered P) (hp : ∀ t a, 0 < P t a) (n : ℕ) :
    Ordered (fun t => (P t).iid n) :=
  Ordered.pi (Q := fun _ : Fin n => P) (fun _ => h) (fun _ => hp)

end Rati.Learning.LikelihoodOrder
