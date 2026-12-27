/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitSlopeLift
import Mathlib.Algebra.Polynomial.Eval.Subring

/-!
# Descending divisibility along an injective coefficient map
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Finset
variable {A B : Type} [CommRing A] [CommRing B] {Q P : A[X]}

/-- If the constant term is a unit, the quotient of two polynomials
can be recovered coefficient by coefficient in the smaller ring. -/
theorem pull_dvd (f : A →+* B) (j : Function.Injective f)
    (l : IsUnit (Q.coeff 0)) (v : Q.map f ∣ P.map f) : Q ∣ P := by
  obtain ⟨G,e⟩ := v
  suffices G ∈ (mapRingHom f).range by
    obtain ⟨W,h⟩ := this
    refine ⟨W,Polynomial.map_injective f j ?_⟩
    rw [Polynomial.map_mul,e,← h,coe_mapRingHom]
  rw [mem_map_range]
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    have h := congrArg (fun U : B[X] => U.coeff n) e
    rw [coeff_map,coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j => (Q.map f).coeff i * G.coeff j),sum_range_succ',Nat.sub_zero,coeff_map] at h
    have a : ∑ i ∈ range n, (Q.map f).coeff (i+1) * G.coeff (n-(i+1)) ∈ f.range := by
      apply Subring.sum_mem
      intro i c
      rw [coeff_map]
      exact f.range.mul_mem (f.mem_range_self _) (ih _ (by rw [mem_range] at c; omega))
    have b := f.range.sub_mem (f.mem_range_self (P.coeff n)) a
    rw [h,add_sub_cancel_left] at b
    obtain ⟨u,y⟩ := l.exists_left_inv
    have t := f.range.mul_mem (f.mem_range_self u) b
    rwa [← mul_assoc,← map_mul,y,map_one,one_mul] at t

end Rati.Condensation.Law.BitPoly
