/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.ProductTransport

/-! # Couplings of finite observations

The two marginal identities are stated for arbitrary tests.
The product coupling takes independent pairs and rearranges
them as a pair of full data sets.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Finset

variable {A B I R : Type*} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
    {Y Z : I → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]

structure Coupling (p : ProbDist A R) (q : ProbDist B R) where
  law : ProbDist (A × B) R
  left : ∀ g : A → R, law.expect (fun x => g x.1) = p.expect g
  right : ∀ g : B → R, law.expect (fun x => g x.2) = q.expect g

variable {p : ∀ i, ProbDist (Y i) R} {q : ∀ i, ProbDist (Z i) R}

def Coupling.tensor (c : ∀ i, Coupling (p i) (q i)) : Coupling (pi p) (pi q) := by
  classical
  let e := fun w : (∀ i, Y i × Z i) => (fun i => (w i).1, fun i => (w i).2)
  refine ⟨(pi fun i => (c i).law).map e, fun g => ?_, fun g => ?_⟩
  · rw [expect_map]
    exact expect_pi_transport (fun i => (c i).law) p (fun _ a => a.1) (fun i => (c i).left) g
  rw [expect_map]
  exact expect_pi_transport (fun i => (c i).law) q (fun _ a => a.2) (fun i => (c i).right) g

theorem Coupling.tensor_expect (c : ∀ i, Coupling (p i) (q i))
    (f : ((∀ i, Y i) × (∀ i, Z i)) → R) :
    (Coupling.tensor c).law.expect f = (pi fun i => (c i).law).expect
      (fun x => f (fun i => (x i).1, fun i => (x i).2)) := by
  classical
  simp only [tensor, expect_map]

def Coupling.independent (p : ProbDist A R) (q : ProbDist B R) : Coupling p q where
  law := p.prod q
  left f := by simp only [expect_product, expect_const]
  right g := by simp only [expect_product, expect_const]

def Coupling.refresh (p q : ProbDist A R) (t : R) (ht : 0 ≤ t) (hu : t ≤ 1) :
    Coupling p (mix t ht hu p q) := by
  classical
  refine ⟨mix t ht hu (p.map (fun x => (x, x))) (p.prod q), fun f => ?_, fun g => ?_⟩
  · simp only [expect_mix, expect_map, expect_product, expect_const]
    ring
  simp only [expect_mix, expect_map, expect_product, expect_const]

theorem Coupling.refresh_expect (p q : ProbDist A R) (t : R) (ht : 0 ≤ t) (hu : t ≤ 1)
    (f : A × A → R) :
    (Coupling.refresh p q t ht hu).law.expect f =
      (1 - t) * p.expect (fun x => f (x, x)) + t * (p.prod q).expect f := by
  classical
  simp only [refresh, expect_mix, expect_map]

end Rati.Learning.ProbDist
