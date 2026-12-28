/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.IndependentProduct

/-!
# Moments of independent finite observations

Different positions may have different laws and alphabets. For centered
observations the second moment of their sum adds exactly.
-/

namespace Rati.Learning.ProbDist
open Finset

variable {α ι R : Type*} [Fintype α] [Fintype ι] [Field R] [LinearOrder R]

theorem expect_sum (p : ProbDist α R) (f : ι → α → R) :
    p.expect (fun x => ∑ i, f i x) = ∑ i, p.expect (f i) := by
  simp only [expect, mul_sum]
  rw [sum_comm]

variable [DecidableEq ι] {Y : ι → Type*} [∀ i, Fintype (Y i)] [IsStrictOrderedRing R]

theorem expect_pi_mul (p : ∀ i, ProbDist (Y i) R) {i j : ι} (hij : i ≠ j)
    (f : Y i → R) (g : Y j → R) :
    (pi p).expect (fun x => f (x i) * g (x j)) = (p i).expect f * (p j).expect g := by
  let G : ∀ k, Y k → R := Function.update (Function.update (fun _ _ => 1) j g) i f
  have h (k) (hi : k ≠ i) (hj : k ≠ j) : G k = fun _ => 1 := by
    simp [G, Function.update_of_ne hi, Function.update_of_ne hj]
  have he {v : ι → R} (hv : ∀ k, k ≠ i → k ≠ j → v k = 1) :
      ∏ k, v k = v i * v j := by
    rw [← mul_prod_erase _ _ (mem_univ i),
      ← mul_prod_erase _ _ (show j ∈ univ.erase i by simp [hij.symm])]
    rw [prod_eq_one (fun k hk => hv k (mem_erase.mp (mem_erase.mp hk).2).1
      (mem_erase.mp hk).1), mul_one]
  have hx (x : ∀ i, Y i) : ∏ k, G k (x k) = f (x i) * g (x j) := by
    rw [he (v := fun k => G k (x k)) (fun k hi hj => by rw [h k hi hj])]
    simp [G, Function.update_of_ne hij.symm]
  simp_rw [← hx]
  rw [expect_pi_prod, he (v := fun k => (p k).expect (G k))
    (fun k hi hj => by rw [h k hi hj, expect_const])]
  simp [G, Function.update_of_ne hij.symm]

theorem expect_pi_sum_sq (p : ∀ i, ProbDist (Y i) R) (f : ∀ i, Y i → R)
    (h : ∀ i, (p i).expect (f i) = 0) :
    (pi p).expect (fun x => (∑ i, f i (x i)) ^ 2) =
      ∑ i, (p i).expect (fun y => f i y ^ 2) := by
  simp only [sq, sum_mul, mul_sum, expect_sum]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single i]
  · exact expect_pi_eval p i (fun y => f i y * f i y)
  · intro j _ hji
    rw [expect_pi_mul p hji (f j) (f i), h, zero_mul]
  · simp

end Rati.Learning.ProbDist
