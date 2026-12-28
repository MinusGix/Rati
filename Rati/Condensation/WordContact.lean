/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.LetterRing

/-!
# Orthogonality gives contact in any coefficient ring

The coefficients of the low-degree terms vanish in the original
ring of masses. Only then do we change rings. This allows even
rings with zero divisors and perturbations in nonprincipal ideals.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

variable {E R : Type} [Fintype E] [CommRing R] {σ : Law E} {n r : ℕ}
    {u : (Fin n → E) → sourceRing σ} {A : Finset (Fin n)}

omit [CommRing R] in
private theorem fiber_zero
    (h : Centered (fun _ => σ) r (fun w => (u w).val)) (l : A.card ≤ r)
    (v : (Fin n → E) → R) (b : Uses A v) (y : R) [DecidableEq R] :
    ∑ w with v w = y, (∏ i ∈ univ \ A, weight σ (w i)) * u w = 0 := by
  let m (w : Fin n → E) := ∏ i ∈ A, σ.p (w i)
  let z (w : Fin n → E) := if v w = y then (m w)⁻¹ else 0
  have k : Uses A z := by
    intro x w t
    have e : m x = m w := prod_congr rfl fun i c => by rw [t i c]
    simp only [z,b t,e]
  have e := h l z k
  apply (sourceRing σ).subtype_injective
  rw [map_sum,map_zero,← e,ProbDist.expect,sum_filter]
  refine sum_congr rfl fun w _ => ?_
  have a : m w ≠ 0 := (prod_pos (fun _ _ => σ.pos _)).ne'
  rw [tensor_apply,← prod_sdiff (subset_univ A)]
  simp only [z, map_mul,map_prod]
  split
  · change _ = _ * m w * (_ * (m w)⁻¹)
    rw [mul_assoc,← mul_assoc (m w),mul_comm (m w),mul_assoc,mul_inv_cancel₀ a,mul_one]
    rfl
  simp

theorem cancel_untouched
    (h : Centered (fun _ => σ) r (fun w => (u w).val)) (l : A.card ≤ r)
    (φ : sourceRing σ →+* R) (v : (Fin n → E) → R) (b : Uses A v) :
    ∑ w, v w * ((∏ i ∈ univ \ A, φ (weight σ (w i))) * φ (u w)) = 0 := by
  classical
  rw [← sum_fiberwise_of_maps_to (g := v) (t := univ.image v)
    (fun _ h => mem_image_of_mem _ h)]
  refine sum_eq_zero fun y _ => ?_
  have e := congrArg φ (fiber_zero h l v b y)
  simp only [map_sum,map_mul,map_prod,map_zero] at e
  refine Eq.trans ?_ ((congrArg (y * ·) e).trans (mul_zero _))
  rw [mul_sum]
  exact sum_congr rfl (fun w d => by rw [(mem_filter.mp d).2])

theorem ideal_contact
    (h : Centered (fun _ => σ) r (fun w => (u w).val))
    (φ : sourceRing σ →+* R) {I : Ideal R} {v : E → R}
    (d : ∀ a, v a - φ (weight σ a) ∈ I) :
    ∑ w, (∏ i, v (w i)) * φ (u w) ∈ I ^ (r + 1) := by
  let δ := fun a => v a - φ (weight σ a)
  have e (w : Fin n → E) : (∏ i, v (w i)) =
      ∑ A ∈ (univ : Finset (Fin n)).powerset, (∏ i ∈ A, δ (w i)) *
        ∏ i ∈ univ \ A, φ (weight σ (w i)) := by
    rw [← prod_add (fun i => δ (w i)) (fun i => φ (weight σ (w i)))]
    simp [δ]
  simp_rw [e, sum_mul,mul_assoc]
  rw [sum_comm]
  apply Ideal.sum_mem
  intro A _
  rcases le_or_gt A.card r with l|l
  · rw [cancel_untouched h l φ _ (fun _ _ b => prod_congr rfl fun i a => by rw [b i a])]
    exact Ideal.zero_mem _
  exact Ideal.sum_mem _ fun w _ => Ideal.mul_mem_right _ _
    (Ideal.pow_le_pow_right l (product_power (fun i _ => d (w i))))

end Rati.Condensation.Law.Marginal.Arithmetic
