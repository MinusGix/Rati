/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PolarBlocks
import Rati.Condensation.ProductFunctional

/-!
# Evaluating an integer polynomial by a signed score

Polarize in separate input blocks. The resulting functional is
linear over the coefficient ring, commutes with changing rings
and respects products in disjoint variables.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Jet
open Finset Function Rati.Learning

open BitPoly MvPolynomial
variable {E R S : Type} [Fintype E] [CommRing R] [CommRing S] {m n : ℕ}
    {b : E → Fin (width m) → Fin n} {w : Fin n → E}

open Classical in
def sees (i x : E) := decide (x = i)

def powerScore (R : Type) [CommRing R] (b : E → Fin (width m) → Fin n)
    (w : Fin n → E) (i : E) (k : ℕ) :=
  polar m ((Polynomial.X : Polynomial R)^k) (sees i ∘ w ∘ b i)

def evaluate (b : E → Fin (width m) → Fin n) (w : Fin n → E) :
    MvPolynomial E R →+ R := functional (powerScore R b w)

theorem evaluate_map (φ : R →+* S) (P : MvPolynomial E R) :
    evaluate b w (MvPolynomial.map φ P) = φ (evaluate b w P) := by
  refine functional_map _ _ _ (fun i k => ?_) P
  simp only [powerScore,← polar_map,Polynomial.map_pow,Polynomial.map_X]

theorem evaluate_C (x : R) : evaluate b w (C x) = x := by
  change functional _ (monomial 0 x) = _
  rw [functional_monomial]
  have a (i : E) : powerScore R b w i 0 = 1 := by
    rw [powerScore,pow_zero,← Polynomial.C_1,polar_C]
  simp only [Finsupp.zero_apply,a,prod_const_one,mul_one]

theorem evaluate_scale (x : R) (P : MvPolynomial E R) :
    evaluate b w (C x * P) = x * evaluate b w P :=
  functional_scale _ _ _

theorem evaluate_coordinates (u : E → Polynomial R) :
    evaluate b w (∏ i, Polynomial.aeval (X i : MvPolynomial E R) (u i)) =
      ∏ i, polar m (u i) (sees i ∘ w ∘ b i) := by
  rw [evaluate,functional_product]
  refine prod_congr rfl fun i _ => ?_
  conv_rhs => rw [(u i).as_sum_support_C_mul_X_pow]
  rw [polar_sum]
  simp only [powerScore,polar_C_mul]

def centeredPower (s : E → R) (k : E → ℕ) : MvPolynomial E R :=
  ∏ i, (X i - C (s i)) ^ k i

theorem evaluate_centered (s : E → R) (k : E → ℕ) :
    evaluate b w (centeredPower s k) =
      ∏ i, polar m ((Polynomial.X - Polynomial.C (s i)) ^ k i) (sees i ∘ w ∘ b i) := by
  let u (i : E) := (Polynomial.X - Polynomial.C (s i)) ^ k i
  have d : centeredPower s k =
      ∏ i, Polynomial.aeval (X i : MvPolynomial E R) (u i) := by
    refine prod_congr rfl fun i _ => ?_
    unfold u
    rw [map_pow,map_sub,Polynomial.aeval_X,Polynomial.aeval_C,MvPolynomial.algebraMap_eq]
  rw [d]
  exact evaluate_coordinates u

end Rati.Condensation.Law.Marginal.Arithmetic.Jet
