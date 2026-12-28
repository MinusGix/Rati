/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Algebra.MvPolynomial.Eval
public import Mathlib.Algebra.Polynomial.AlgebraMap
import Mathlib.Algebra.Polynomial.Degree.Support
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# A product of linear functionals on separate variables

The image of each power is specified independently. Powers of
the same variable need not be evaluated multiplicatively.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic.Jet
open Finset Function

open MvPolynomial
variable {E R S : Type} [Fintype E] [CommRing R] [CommRing S]

def functional (w : E → ℕ → R) : MvPolynomial E R →+ R where
  toFun P := Finsupp.linearCombination R (fun b : E →₀ ℕ => ∏ i, w i (b i)) P.coeff
  map_zero' := map_zero _
  map_add' P Q := map_add _ P.coeff Q.coeff

theorem functional_monomial (w : E → ℕ → R) (b : E →₀ ℕ) (x : R) :
    functional w (monomial b x) = x * ∏ i, w i (b i) :=
  Finsupp.linearCombination_single R x b

theorem functional_scale (w : E → ℕ → R) (x : R) (P : MvPolynomial E R) :
    functional w (C x * P) = x * functional w P := by
  induction P using MvPolynomial.induction_on' with
  | monomial b c => rw [C_mul_monomial,functional_monomial,functional_monomial,mul_assoc]
  | add _ _ a b => rw [mul_add,map_add,a,b,map_add,mul_add]

theorem functional_map (φ : R →+* S) (w : E → ℕ → R) (v : E → ℕ → S)
    (a : ∀ i n, v i n = φ (w i n)) (P : MvPolynomial E R) :
    functional v (MvPolynomial.map φ P) = φ (functional w P) := by
  induction P using MvPolynomial.induction_on' with
  | monomial b c =>
    simp only [map_monomial,functional_monomial,map_mul,map_prod,a]
  | add _ _ d b => rw [map_add,map_add,d,b,map_add,map_add]

theorem functional_product (w : E → ℕ → R) (f : E → Polynomial R) :
    functional w (∏ i, Polynomial.aeval (X i : MvPolynomial E R) (f i)) =
      ∏ i, ∑ k ∈ (f i).support, (f i).coeff k * w i k := by
  classical
  have e (i) : Polynomial.aeval (X i : MvPolynomial E R) (f i) =
      ∑ k ∈ (f i).support, monomial (Finsupp.single i k) ((f i).coeff k) := by
    conv_lhs => rw [(f i).as_sum_support_C_mul_X_pow]
    simp only [map_sum,map_mul,map_pow,Polynomial.aeval_X,Polynomial.aeval_C,
      algebraMap_eq,X_pow_eq_monomial,C_mul_monomial,mul_one]
  simp_rw [e]
  rw [prod_univ_sum,map_sum,prod_univ_sum]
  refine sum_congr rfl fun g _ => ?_
  rw [← monomial_sum_prod,functional_monomial,prod_mul_distrib]
  refine congrArg (_ * ·) (prod_congr rfl fun i _ => ?_)
  simp [Finsupp.single_apply]

end Rati.Condensation.Law.Marginal.Arithmetic.Jet
