/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PolynomialScore
import Rati.Condensation.BlockPinning
import Rati.Condensation.SourceSeeds

/-!
# The independence order of a centered monomial

A block uses only indicators of its assigned letter. Observing
full letters within any blocks still costs at least the sum of
the exponents before the centered monomial can be detected.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Jet
open Finset Function Rati.Learning

open BitPoly TwoReader
variable {E : Type} [Fintype E] [Nontrivial E] {σ : Law E} {m n : ℕ}

theorem sees_push (σ : Law E) (i : E) :
    σ.Push (toss (σ.p i) ⟨σ.pos i,letter_lt_one σ i⟩) (sees i) := by
  classical
  have t : σ.mass (sees i) true = σ.p i := by simp [mass,sees]
  intro d
  cases d
  · have a := σ.mass_sum (sees i)
    rw [Fintype.sum_bool,t] at a
    change σ.mass (sees i) false = 1 - σ.p i
    linarith
  exact t

theorem power_below (σ : Law E) (i : E) (k : ℕ) (l : k ≤ m) :
    OrthogonalBelow σ k (fun w => polar m
      ((Polynomial.X - Polynomial.C (σ.p i)) ^ k) (sees i ∘ w)) := by
  have d : ((Polynomial.X - Polynomial.C (σ.p i)) ^ k).natDegree ≤ m := by
    simpa only [Polynomial.natDegree_pow,Polynomial.natDegree_X_sub_C,mul_one] using l
  exact (polar_below (σ := toss (σ.p i) ⟨σ.pos i,letter_lt_one σ i⟩) (k := k)
    d (dvd_refl _)).pullback (sees_push σ i)

theorem centered_below {b : E → Fin (width m) → Fin n} (h : Separate σ univ b)
    (k : E → ℕ) (l : ∀ i, k i ≤ m) :
    OrthogonalBelow σ (∑ i, k i) (fun w => evaluate b w (centeredPower σ.p k)) := by
  simp only [evaluate_centered]
  exact h k _ (fun i _ => power_below σ i (k i) (l i))

end Rati.Condensation.Law.Marginal.Arithmetic.Jet
