/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.IndependentProduct

/-! # Transporting independent observations

Independent coordinate transformations preserve the product
of the transported laws. Testing against arbitrary functions
avoids imposing decidable equality on either family.
-/

noncomputable section
namespace Rati.Learning.ProbDist
open Finset

variable {A B I R : Type*} [Fintype A] [Fintype B] [Fintype I] [DecidableEq I]
    {Y Z : I → Type*} [∀ i, Fintype (Y i)] [∀ i, Fintype (Z i)]
    [Field R] [LinearOrder R] [IsStrictOrderedRing R]

theorem pi_map [∀ i, DecidableEq (Z i)] (p : ∀ i, ProbDist (Y i) R) (f : ∀ i, Y i → Z i) :
    (pi p).map (fun x i => f i (x i)) = pi fun i => (p i).map (f i) := by
  ext y
  simp only [map_apply, pi_apply]
  rw [Fintype.prod_sum (fun i a => if f i a = y i then p i a else 0)]
  refine sum_congr rfl fun x _ => ?_
  simp [Finset.prod_ite_zero, funext_iff]

theorem expect_pi_transport (p : ∀ i, ProbDist (Y i) R) (q : ∀ i, ProbDist (Z i) R)
    (f : ∀ i, Y i → Z i) (h : ∀ i (g : Z i → R), (p i).expect (fun a => g (f i a)) =
      (q i).expect g) (g : (∀ i, Z i) → R) :
    (pi p).expect (fun x => g (fun i => f i (x i))) = (pi q).expect g := by
  classical
  have he (i) : (p i).map (f i) = q i := by
    ext z
    simpa [map_apply, expect, mul_ite] using h i (fun a => if a = z then 1 else 0)
  rw [← expect_map (fun x i => f i (x i)) (pi p), pi_map, funext he]

theorem expect_product (p : ProbDist A R) (q : ProbDist B R) (g : A × B → R) :
    (p.prod q).expect g = p.expect fun a => q.expect fun b => g (a, b) := by
  simp only [expect, Fintype.sum_prod_type, prod_apply, mul_sum, mul_assoc]

end Rati.Learning.ProbDist
