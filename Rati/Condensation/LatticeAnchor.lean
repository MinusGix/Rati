/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.MassBasis
import Rati.Condensation.IntegerMesh

/-!
# Normalization on the source grid

The common divisor of the coordinates of one can be paid for by
the source itself. Its reciprocal belongs to the source ring.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Consensus Submodule.IsPrincipal
variable {J : Type} [Fintype J]

private theorem content (c : J → ℤ) :
    ∃ (g : ℕ) (a u : J → ℤ), (∀ j, c j = u j * g) ∧ ∑ j, c j * a j = (g : ℤ) := by
  let I := Ideal.span (Set.range c)
  let g := generator I
  have w (j : J) : ∃ z : ℤ, c j = z * g :=
    (mem_iff_eq_smul_generator I).mp (Ideal.subset_span (Set.mem_range_self j))
  choose u e using w
  obtain ⟨a,t⟩ := (Submodule.mem_span_range_iff_exists_fun ℤ (v := c)).mp (generator_mem I)
  have b : ∑ j, c j * a j = g := by simpa only [smul_eq_mul,mul_comm] using! t
  rcases Int.natAbs_eq g with h|h
  · exact ⟨_,a,u,fun j => (e j).trans (congrArg _ h),b.trans h⟩
  refine ⟨g.natAbs,-a,-u,fun j => ?_,?_⟩
  · rw [e,Pi.neg_apply,neg_mul,← mul_neg,← h]
  simp only [Pi.neg_apply,mul_neg,sum_neg_distrib,b,neg_eq_iff_eq_neg,h.symm]

theorem anchor {A : Subring ℝ} {b : J → ℝ} (u : ∀ j, b j ∈ A)
    {c : J → ℤ} (e : ∑ j, (c j : ℝ) * b j = 1) :
    ∃ g : ℕ, 0 < g ∧ (g : ℝ)⁻¹ ∈ A ∧ ∃ a : J → ℂ,
      (∀ j, Mesh g (a j)) ∧ ∑ j, (c j : ℂ) * a j = 1 := by
  obtain ⟨g,v,w,l,t⟩ := content c
  have y : (g : ℝ) * (∑ j, (w j : ℝ) * b j) = 1 := by
    rw [mul_sum,← e]
    exact sum_congr rfl fun j _ => by
      rw [l,Int.cast_mul,Int.cast_natCast,← mul_assoc,mul_comm (g:ℝ)]
  have p : 0 < g := Nat.pos_of_ne_zero fun h => by simp [h] at y
  refine ⟨g,p,?_,fun j => (v j : ℂ) / g,
    fun j => ⟨v j,mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr p.ne')⟩,?_⟩
  · rw [← eq_inv_of_mul_eq_one_right y]
    exact A.sum_mem fun j _ => A.mul_mem (by simp) (u j)
  simp only [← mul_div_assoc,← sum_div,← Int.cast_mul,← Int.cast_sum,t,Int.cast_natCast,
    div_self (show (g:ℂ) ≠ 0 from Nat.cast_ne_zero.mpr p.ne')]

end Rati.Condensation.Law.Marginal.Arithmetic
