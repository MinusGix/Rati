/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.IsolatedEvent
import Rati.Condensation.FlatDegree

/-!
# Low-order coordinate tests eliminate low powers of a perturbation
-/

noncomputable section
namespace Rati.Condensation.Law.Flat
open Rati.Learning Polynomial

open Marginal

variable {E : Type} [Fintype E] {μ : Law E} {n r : ℕ}

/-- The perturbed product law as a polynomial in the displacement. -/
theorem expand_word (μ : Law E) (b : E → ℝ) (z : ℝ[X]) (w : Fin n → E) :
    (∏ i, (C (μ.p (w i)) + C (b (w i)) * z)) =
      ∑ A ∈ (Finset.univ : Finset (Fin n)).powerset,
        C ((μ.iid n).p w * ∏ i ∈ A, b (w i) / μ.p (w i)) * z ^ A.card := by
  have a (i : Fin n) : C (μ.p (w i)) + C (b (w i)) * z =
      C (μ.p (w i)) * (1 + C (b (w i) / μ.p (w i)) * z) := by
    rw [mul_add, mul_one, ← mul_assoc, ← map_mul, mul_div_cancel₀ _ (μ.pos _).ne']
  simp_rw [a]
  rw [Finset.prod_mul_distrib, Finset.prod_one_add, Finset.mul_sum]
  refine Finset.sum_congr rfl fun A _ => ?_
  rw [iid_apply, Finset.prod_mul_distrib, Finset.prod_const, map_mul, map_prod, map_prod,
    mul_assoc]

/-- Orthogonality kills every term of degree at most r. -/
theorem expand_centered {u : (Fin n → E) → ℝ} (h : Centered (fun _ => μ) r u)
    (b : E → ℝ) (z : ℝ[X]) :
    z ^ (r + 1) ∣ ∑ w, C (u w) * ∏ i, (C (μ.p (w i)) + C (b (w i)) * z) := by
  simp_rw [expand_word μ b z, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.dvd_sum
  intro A _
  rcases le_or_gt A.card r with l | l
  · have a : ∑ w, (μ.iid n).p w * (u w * ∏ i ∈ A, b (w i) / μ.p (w i)) = 0 :=
      h l _ (fun _ _ p => Finset.prod_congr rfl fun i a => by rw [p i a])
    simp only [← mul_assoc, ← Finset.sum_mul, ← map_mul, ← map_sum]
    have t : ∑ w, u w * (μ.iid n).p w * (∏ i ∈ A, b (w i) / μ.p (w i)) = 0 := by
      simpa only [mul_comm (u _) ((μ.iid n).p _), mul_assoc] using a
    rw [t, map_zero, zero_mul]
    exact dvd_zero _
  exact Finset.dvd_sum fun _ _ => dvd_mul_of_dvd_right
    (dvd_mul_of_dvd_right (pow_dvd_pow _ l) _) _

end Rati.Condensation.Law.Flat
