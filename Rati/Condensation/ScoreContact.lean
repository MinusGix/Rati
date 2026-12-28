/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedIsolation
import Rati.Condensation.PointIdeal
import Rati.Condensation.WordContact

/-!
# The polynomial of a signed score

Adjust one formal probability by the normalization error. This
keeps the total exactly one in the polynomial ring, so contact
holds in every direction in the ambient space.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Jet
open Finset Function Rati.Learning

open MvPolynomial
variable {E : Type} [Fintype E] {σ : Law E} {x : ℝ} {n r : ℕ}
    {f : (Fin n → E) → ℤ}

theorem score_mem (h : Realizes σ r x f) : x ∈ sourceRing σ := by
  rw [← h.mean]
  exact sum_mem fun w _ => mul_mem (prod_mem fun i _ => (weight σ (w i)).property)
    (intCast_mem _ _)

theorem corrected_variables (σ : Law E) :
    ∃ v : E → MvPolynomial E ℤ, ∑ i, v i = 1 ∧
      ∀ i, MvPolynomial.map (Int.castRingHom ℝ) (v i) - C (σ.p i) ∈ atPoint σ.p.prob := by
  classical
  obtain ⟨d⟩ := σ.nonempty
  let v (i : E) : MvPolynomial E ℤ := X i + (if i = d then 1 - ∑ j, X j else 0)
  refine ⟨v,by simp [v,sum_add_distrib],fun i => ?_⟩
  rw [atPoint_ker,RingHom.mem_ker]
  by_cases e : i = d
  · simp [v,e,σ.p.sum_eq_one]
  simp [v,e]

theorem score_contact (h : Realizes σ r x f) :
    ∃ P, Contact σ.p.prob (r+1) x P := by
  obtain ⟨v,b,d⟩ := corrected_variables σ
  let q : sourceRing σ := ⟨x,score_mem h⟩
  let u (w) := (f w : sourceRing σ) - q
  have t : Centered (fun _ => σ) r (fun w => (u w).val) := by
    change Centered (fun _ => σ) r (fun w => (sourceRing σ).subtype (u w))
    simp only [u,map_sub,map_intCast]
    exact below_succ.mp h
  let φ : sourceRing σ →+* MvPolynomial E ℝ := C.comp (sourceRing σ).subtype
  let ι := MvPolynomial.map (Int.castRingHom ℝ) (σ := E)
  have p : ∑ w : Fin n → E, ∏ i, ι (v (w i)) = 1 := by
    rw [← Fintype.prod_sum (κ := fun _ : Fin n => E) (fun _ a => ι (v a))]
    simp only [← map_sum,b,map_one,prod_const_one]
  refine ⟨∑ w, (∏ i, v (w i)) * (f w : MvPolynomial E ℤ),?_⟩
  change ι _ - φ q ∈ _
  have z := ideal_contact t φ (I := atPoint σ.p.prob) (v := fun i => ι (v i)) d
  simp only [u,map_sub,map_intCast,mul_sub,sum_sub_distrib,← sum_mul,p,one_mul] at z
  simpa only [map_sum,map_prod,map_mul,map_intCast] using z

end Rati.Condensation.Law.Marginal.Arithmetic.Jet
