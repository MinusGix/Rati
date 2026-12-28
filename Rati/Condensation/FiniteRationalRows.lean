/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.FiniteFieldRows
import Rati.Condensation.BitRationalRows

/-!
# Rational rows on an arbitrary finite common source

In this case a ring test and the mixed ideal suffice. The source
can have transcendental probabilities.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Marginal.Arithmetic
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D]
    {μ : Law E} {σ : Law J} {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ}

theorem inverse_den_mem {A : Subring ℝ} {q : ℚ} (h : (q : ℝ) ∈ A) :
    (q.den : ℝ)⁻¹ ∈ A := by
  obtain ⟨a,b,e⟩ := q.isCoprime_num_den
  have l : ((a : ℝ) * q + b) * q.den = 1 := by
    rw [add_mul,mul_assoc,Rat.cast_def,div_mul_cancel₀ _ (Nat.cast_ne_zero.mpr q.den_pos.ne')]
    exact_mod_cast e
  rw [← eq_inv_of_mul_eq_one_left l]
  exact A.add_mem (A.mul_mem (intCast_mem A a) h) (intCast_mem A b)

omit [Fintype E] in
/-- Choose one uniform alphabet for every row. -/
theorem RationalRows.uniform [Finite E] (a : RationalRows K) (h : Mixed σ)
    (b : ∀ e d, K e d ∈ sourceRing σ) :
    ∃ N : ℕ, 0 < N ∧ σ.DrawsUniform N ∧ ∀ e, HasDenominator N (K e) := by
  let _ := Fintype.ofFinite E
  choose q t using a
  let v := fun z : E × D => (q z.1 z.2).den
  let N := ∏ z, v z
  have l : 0 < N := Finset.prod_pos fun _ _ => Rat.den_pos _
  refine ⟨N,l,h.uniform l ?_,fun e => (commonDen_iff (K e).nonneg (t e)).mpr ?_⟩
  · simp only [N,Nat.cast_prod,← Finset.prod_inv_distrib]
    exact (sourceRing σ).prod_mem fun z _ => inverse_den_mem (by rw [t]; exact b _ _)
  exact Finset.lcm_dvd fun d _ => Finset.dvd_prod_of_mem v (Finset.mem_univ (e,d))

theorem finite_rational_fraction_iff (a : RationalRows K)
    (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i)) (common : info μ x = μ.H j) :
    FreeFraction (ExactCode μ x K) ↔ directPrice μ x K = 0 ∧
      ((¬∃ e d, K e d ∈ Ioo (0 : ℝ) 1) ∨ Mixed σ) ∧ ∀ e d, K e d ∈ sourceRing σ := by
  refine ⟨fun v => ⟨v.orders.direct,(v.orders.constraints u read common).imp_right And.left,
    fun e d => (v.orders.recurring u read common e d).mem⟩,?_⟩
  rintro ⟨p,w,b⟩
  rcases w with w|w
  · exact ⟨1,zero_lt_one,fun _ _ _ _ => (full_of_no_split p w).one_full _ _⟩
  obtain ⟨N,l,h,t⟩ := a.uniform w b
  exact free_of_rows (m := 1) u read common h l p (by simpa using t)

end Rati.Condensation.TwoReader.Experiment
