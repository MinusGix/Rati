/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedContact
import Rati.Condensation.ProbabilityLocus
import Rati.Condensation.ScalarRows

/-!
# An arithmetic test for each fixed order on a mixed common source

For every nonzero channel entry choose its own polynomial.
The test uses only the point and its nonnegative real locus.
All the resulting draws can be made simultaneously.
-/

noncomputable section
namespace Rati.Condensation.TwoReader.Experiment
open Real Set Rati.Learning Law

open Function Marginal Marginal.Arithmetic
variable {E J X D : Type} [Fintype E] [Fintype J] [Fintype D] {μ : Law E} {σ : Law J}
    {x : Bool → E → X} {j : E → J} {K : Channel E D ℝ} {κ : Law D} {r : ℕ}

def PolynomialValue (σ : Law J) (k : ℕ) (q : ℝ) :=
  ∃ P : MvPolynomial J ℤ, Jet.Contact σ.p.prob k q P ∧
    ∀ y ∈ Jet.locus σ, 0 < Jet.substitute y P

theorem polynomial_value_iff {q : ℝ} :
    PolynomialValue σ (r+1) q ↔ Signed σ r q ∧ Positive σ q := by
  rw [signed_contact_iff]
  refine ⟨fun ⟨P,c,b⟩ => ⟨⟨P,c⟩,c.signs.mpr b⟩,?_⟩
  rintro ⟨⟨P,c⟩,a⟩
  exact ⟨P,c,c.signs.mp a⟩

theorem finite_order_polynomial_iff (u : μ.Push σ j) (read : ∀ i, FactorsThrough j (x i))
    (common : info μ x = μ.H j) (m : Mixed σ)
    (l : 1 ≤ r ∨ ∀ e d, IsAlgebraic ℚ (K e d)) :
    (∃ n : ℕ, 0 < n ∧ ExactCode μ x K n (r+1) 0) ↔ directPrice μ x K = 0 ∧
      ∀ e d, 0 < K e d → PolynomialValue σ (r+1) (K e d) := by
  simp only [finite_order_signed_iff u read common m l,polynomial_value_iff]

theorem finite_tag_order_iff (m : Mixed σ)
    (l : 1 ≤ r ∨ ∀ d, IsAlgebraic ℚ (κ.p d)) :
    (∃ n : ℕ, 0 < n ∧ Supplies σ κ n (r+1)) ↔
      ∀ d, PolynomialValue σ (r+1) (κ.p d) := by
  rw [supply_order_iff]
  simp only [polynomial_value_iff]
  refine ⟨?_,fun a => Sampling.realize m (fun d => (a d).1) (fun d => (a d).2)⟩
  rintro ⟨n,f,b⟩ d
  have v := row_event b d
  exact ⟨signed_of_event v,positive_of_event v (κ.pos d)
    (l.elim v.algebraic fun t => t d)⟩

end Rati.Condensation.TwoReader.Experiment
