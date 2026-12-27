/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DisjointDraws
import Rati.Condensation.BlockPinning
import Rati.Condensation.BitIntegral

/-!
# Sharp alphabet size for two everywhere-disagreeing draws
-/

noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial Rati.Learning Marginal

open TwoReader Set
variable {σ : Law Bool} {N : ℕ}

/-- No nontrivial uniform draw is possible from an algebraic integer. -/
theorem no_uniform (h : IsIntegral ℤ (σ.p true)) (l : 1 < N) : ¬ σ.DrawsUniform N := by
  rintro ⟨m,_,f,u⟩
  have a : aeval (σ.p true) (massPoly f ⟨0,by omega⟩) = (↑((N : ℚ)⁻¹) : ℝ) := by
    rw [mass_eval,u]
    simp
  obtain ⟨y,e⟩ := integral_value h a
  have t : (N : ℤ) * y = 1 := by
    apply Int.cast_injective (α := ℚ)
    rw [Int.cast_mul, e,Int.cast_natCast, Int.cast_one, mul_inv_cancel₀ (by positivity)]
  have p : IsUnit (N : ℤ) := isUnit_iff_dvd_one.mpr ⟨y,t.symm⟩
  have v := Int.isUnit_eq_one_or p
  omega

/-- The golden-ratio conjugate needs all three symbols. -/
theorem golden_draws (h : σ.p true ^ 2 + σ.p true = 1) :
    DisjointDraws σ (Fin 3) ∧ ¬ DisjointDraws σ (Fin 2) := by
  let Q := (X ^ 2 + (X - 1) : ℤ[X])
  have z : aeval (σ.p true) Q = 0 := by
    simp only [Q,map_add,map_pow,aeval_X,map_sub,map_one]
    linarith only [h]
  have m : Q.Monic := monic_X_pow_add (by rw [← C_1,degree_X_sub_C]; norm_num)
  obtain ⟨n,f,g,v,u⟩ := selectors (Q := Q) (by norm_num [Q]) (by norm_num [Q])
  rw [two_draws_iff]
  exact ⟨⟨n,f,g,v,u σ z⟩, no_uniform ⟨Q,m,z⟩ (by decide)⟩

theorem three_needed :
    ∃ σ : Law Bool, DisjointDraws σ (Fin 3) ∧ ¬ DisjointDraws σ (Fin 2) := by
  have c : Continuous (fun p : ℝ => p ^ 2 + p) := (continuous_id.pow 2).add continuous_id
  obtain ⟨p,h,e⟩ := intermediate_value_Icc (zero_le_one' ℝ) c.continuousOn
    (show (1 : ℝ) ∈ Icc (0 ^ 2 + 0) (1 ^ 2 + 1) by norm_num)
  have v : p ∈ Ioo (0 : ℝ) 1 := by
    refine ⟨h.1.lt_of_ne ?_,h.2.lt_of_ne ?_⟩ <;> rintro rfl <;> norm_num at e
  exact ⟨toss p v, golden_draws e⟩

end Rati.Condensation.Law.BitPoly
