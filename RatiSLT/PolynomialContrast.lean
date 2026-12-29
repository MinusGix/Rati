/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OrderFloor
import RatiSLT.PooledPolynomial

/-! # A single coefficient gives a lower bound on uncertainty

The witnesses fix all the other moments through the imposed
degree bound. They work for every polynomial of that degree and
every schedule, including those with empty or one-action records.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter LawFamily Experiments Panels
open scoped ENNReal Topology

variable {S : Schedule} {n : ℕ} {μ ν : Population} {g : Population → ℝ} {r : ℝ}
variable {d k : ℕ} {p : Polynomial ℝ}

theorem polynomial_average_bounded (hp : p.natDegree ≤ d) (μ : Population) :
    polynomialAverage p μ = ∑ j ∈ Finset.range (d + 1), p.coeff j * moment j μ := by
  apply (polynomial_mean p μ).trans
  apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hp))
  intro j _ hj
  rw [Finset.mem_range, not_lt] at hj
  rw [Polynomial.coeff_eq_zero_of_natDegree_lt hj, zero_mul]

theorem OrderWitness.polynomial (h : OrderWitness k (d + 1) μ ν) (hk : k ≤ d)
    (hp : p.natDegree ≤ d) :
    polynomialAverage p μ - polynomialAverage p ν = p.coeff k * (moment k μ - moment k ν) := by
  rw [polynomial_average_bounded hp, polynomial_average_bounded hp, ← Finset.sum_sub_distrib,
    Finset.sum_eq_single_of_mem k (Finset.mem_range.mpr (Nat.lt_succ_of_le hk)), mul_sub]
  exact fun j hj hn => by rw [h.apart j (Finset.mem_range.mp hj) hn, sub_self]

theorem polynomial_contrast (hp : p.natDegree ≤ d) (μ ν : Population) :
    polynomialAverage p μ - polynomialAverage p ν =
      ∑ i : Fin d, p.coeff (i.val + 1) * (moment (i.val + 1) μ - moment (i.val + 1) ν) := by
  rw [polynomial_average_bounded hp, polynomial_average_bounded hp,
    ← Finset.sum_sub_distrib, Finset.sum_range_succ', moment_zero, moment_zero, sub_self,
    add_zero, ← Fin.sum_univ_eq_sum_range]
  exact Finset.sum_congr rfl fun _ _ => (mul_sub _ _ _).symm

/-- The coefficient cannot be masked by any of the others,
including larger coefficients of higher degree. -/
theorem coefficient_floor (hk : 0 < k) (hd : k ≤ d) :
    ∃ C > (0 : ℝ), ∀ (S : Schedule) n (p : Polynomial ℝ), p.natDegree ≤ d →
      |p.coeff k| * S.orderScale k n ≤ C * S.modulus n (polynomialAverage p) := by
  obtain ⟨μ, ν, h⟩ := order_witness hk (Nat.lt_succ_of_le hd)
  obtain ⟨c, hc, hl⟩ := h.lower hk (Nat.lt_succ_of_le hd)
  have hh := abs_pos.mpr (sub_ne_zero.mpr h.gap.ne')
  refine ⟨(c * |moment k μ - moment k ν|)⁻¹, by positivity, fun S n p hp => ?_⟩
  rw [le_inv_mul_iff₀ (mul_pos hc hh)]
  have hu := hl S n _ (polynomialAverage_continuous p) (polynomialAverage_affine p)
  rw [h.polynomial hd hp, abs_mul] at hu
  exact (le_of_eq (by ring)).trans hu

theorem Schedule.polynomial_ceiling (S : Schedule) (n : ℕ) (hp : p.natDegree ≤ d) :
    S.modulus n (polynomialAverage p) ≤
      ∑ i : Fin d, |p.coeff (i.val + 1)| * S.modulus n (moment (i.val + 1)) := by
  apply (S.modulus_le_iff n (polynomialAverage_continuous _)).mpr
  intro μ ν h
  rw [polynomial_contrast hp]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  refine Finset.sum_le_sum fun i _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (S.modulus_bound n (continuous_moment _) h) (abs_nonneg _)

end Rati.SLT.DiscountProbe.FreshPanel
