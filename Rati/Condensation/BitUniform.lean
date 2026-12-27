/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.BitRationalValue
import Rati.Condensation.BitValues
import Rati.Condensation.DisjointDraws

/-!
# All uniform draws from a bit of arbitrary bias
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open BitPoly Polynomial Filter
variable {σ : Law Bool} {Q : ℤ[X]} {N : ℕ}

theorem DrawsUniform.disjoint (h : σ.DrawsUniform N) (l : 1 < N) :
    DisjointDraws σ (Fin N) := by
  obtain ⟨m,_,f,t⟩ := h
  let _ := Fin.nontrivial_iff_two_le.mpr l
  let _ : NeZero N := ⟨by omega⟩
  obtain ⟨z,v⟩ := exists_ne (0 : Fin N)
  refine ⟨m,f,fun w => f w + z,fun w e => v (add_left_cancel
    (e.symm.trans (add_zero (f w)).symm)),fun d => ?_⟩
  rw [t,← t (d - z)]
  refine Finset.sum_congr rfl fun w _ => ?_
  by_cases e : f w + z = d <;> simp [eq_sub_iff_add_eq,e]

theorem DrawsUniform.den (h : σ.DrawsUniform N) (n : 0 < N)
    (i : Irreducible Q) (z : aeval (σ.p true) Q = 0) :
    IsCoprime Q (C (N : ℤ)) := by
  obtain ⟨m,_,f,t⟩ := h
  let P := massPoly f ⟨0,n⟩
  have a : aeval (σ.p true) (1 - P * C (N : ℤ)) = 0 := by
    unfold P
    rw [map_sub,map_one,map_mul,mass_eval,t,aeval_C,map_natCast,
      inv_mul_cancel₀ (Nat.cast_ne_zero.mpr n.ne'),sub_self]
  obtain ⟨G,b⟩ := int_dvd i z a
  exact ⟨G,P,by rw [mul_comm G,← b,sub_add_cancel]⟩

theorem uniform_of_den (n : 0 < N) (i : Irreducible Q) (z : aeval (σ.p true) Q = 0)
    (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q)) (v : IsCoprime Q (C (N : ℤ))) :
    σ.DrawsUniform N := by
  have s : ∑ _ : Fin N, (N : ℝ)⁻¹ = 1 := by
    simp [mul_inv_cancel₀ (Nat.cast_ne_zero.mpr n.ne' : (N : ℝ) ≠ 0)]
  obtain ⟨m,b,f,t⟩ := ((eventually_gt_atTop 0).and
    (draw_values i z l r s (fun _ => inverse_positive v n z))).exists
  exact ⟨m,b,f,congrFun t⟩

/-- A finite word can be partitioned into N equal masses exactly
when the endpoints pass and the base covers every prime of N. -/
theorem bit_uniform_iff (σ : Law Bool) (n : 1 < N) :
    σ.DrawsUniform N ↔ ∃ Q : ℤ[X], Irreducible Q ∧ aeval (σ.p true) Q = 0 ∧
      IsUnit (eval 0 Q) ∧ IsUnit (eval 1 Q) ∧ ∃ m : ℕ, N ∣ base Q ^ m := by
  have b : 0 < N := by omega
  constructor
  · intro h
    obtain ⟨Q,i,z,l,r⟩ := (disjoint_draws_iff σ).mp ⟨_,h.disjoint n⟩
    exact ⟨Q,i,z,l,r,(base_power_iff l (base_pos i z) b).mp (h.den b i z)⟩
  rintro ⟨Q,i,z,l,r,h⟩
  exact uniform_of_den b i z l r ((base_power_iff l (base_pos i z) b).mpr h)

end Rati.Condensation.Law
