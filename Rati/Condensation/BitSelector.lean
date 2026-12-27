/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitInverse
import Mathlib.Topology.Algebra.Polynomial
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.Ring.GeomSum

/-!
# A polynomial selector with two equal pairs and a fifth branch
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

open Set Finset
variable {Q : ℤ[X]}

/-- Both classes have full support at every interior root. -/
theorem positive_selectors (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q)) :
    ∃ A B S : ℤ[X], Admissible A ∧ Admissible B ∧ Admissible S ∧
      A + A + B + B + S = 1 ∧ (∀ p : ℝ, aeval p Q = 0 → aeval p B = aeval p S) ∧
      ∀ p ∈ Ioo (0 : ℝ) 1, 0 < aeval p A ∧ 0 < aeval p S := by
  obtain ⟨V,v,u⟩ := cross_inverse l r
  have c : Continuous (fun x : ℝ => aeval x V) := V.continuous_aeval
  obtain ⟨x,_,b⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr zero_le_one)
    c.continuousOn
  obtain ⟨m,h⟩ := exists_nat_gt (aeval x V)
  let D := 1 - 2 * cross
  let S := D ^ m
  let G := ∑ i ∈ range m, D ^ i
  have y (t : ℝ) (a : t ∈ Icc (0 : ℝ) 1) :
      0 < aeval t D ∧ aeval t D ≤ 1 := by
    have e := cross_le a
    simp only [D,map_sub,map_mul,map_one,map_ofNat]
    constructor <;> linarith only [e.1,e.2]
  have s (t : ℝ) (a : t ∈ Icc (0 : ℝ) 1) : 0 < aeval t S := by
    unfold S
    rw [map_pow]
    exact pow_pos (y t a).1 _
  have good (P : ℤ[X]) (w : ∀ t ∈ Icc (0 : ℝ) 1, 0 < aeval t P) :
      Admissible (cross * P) := by
    rw [cross, mul_assoc]
    exact (of_positive w).right.left
  have first (t : ℝ) (a : t ∈ Icc (0 : ℝ) 1) : 0 < aeval t (G - V * S) := by
    rw [map_sub, map_mul, sub_pos]
    have z := mul_lt_mul_of_pos_right ((b a).trans_lt h) (s _ a)
    refine z.trans_le ?_
    unfold G S
    rw [map_sum, map_pow, ← nsmul_eq_mul, ← card_range m, ← sum_const]
    simp only [card_range]
    exact sum_le_sum fun i w => by
      rw [map_pow]
      exact pow_le_pow_of_le_one (y t a).1.le (y t a).2 (mem_range.mp w).le
  refine ⟨cross * (G - V * S),cross * (V * S),S,good _ first,good _ ?_,of_positive s,?_,?_,?_⟩
  · intro t a
    rw [map_mul]
    exact mul_pos (v t a) (s t a)
  · have e : G * (D - 1) = S - 1 := geom_sum_mul D m
    rw [show D - 1 = -(2 * cross) by unfold D; ring] at e
    linear_combination -e
  · intro p z
    rw [map_mul, map_mul, ← mul_assoc, u p z, one_mul]
  intro p z
  have a : p ∈ Icc (0 : ℝ) 1 := Ioo_subset_Icc_self z
  rw [map_mul]
  refine ⟨mul_pos ?_ (first p a),s p a⟩
  rw [cross,map_mul,map_sub,map_one,aeval_X]
  exact mul_pos z.1 (sub_pos.mpr z.2)

/-- The equal branches of a draw will have sizes two and three.
Away from the specified roots, one branch of the triple can differ. -/
theorem selector_polynomials (l : IsUnit (eval 0 Q)) (r : IsUnit (eval 1 Q)) :
    ∃ A B S : ℤ[X], Admissible A ∧ Admissible B ∧ Admissible S ∧
      A + A + B + B + S = 1 ∧ ∀ p : ℝ, aeval p Q = 0 → aeval p B = aeval p S := by
  obtain ⟨A,B,S,a,b,s,h,e,_⟩ := positive_selectors l r
  exact ⟨A,B,S,a,b,s,h,e⟩

end Rati.Condensation.Law.BitPoly
