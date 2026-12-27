/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitRadical
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Residue classes of monomials at reciprocal radicals
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {d r : ℕ} {p : ℝ} {P F : ℤ[X]}

/-- The polynomial at residue r in the decomposition
P(X) = ∑ X^r P_r(X^d). -/
def sectionPoly (d r : ℕ) : ℤ[X] →+ ℤ[X] where
  toFun P := P.sum fun n a => if n % d = r then monomial (n / d) a else 0
  map_zero' := by simp
  map_add' _ _ := sum_add_index _ _ _ (fun _ => by simp) fun _ _ _ => by split <;> simp

theorem section_monomial (d r n : ℕ) (a : ℤ) :
    sectionPoly d r (monomial n a) = if n % d = r then monomial (n / d) a else 0 := by
  exact sum_monomial_index a (fun i b => if i % d = r then monomial (i / d) b else 0) (by simp)

theorem section_C_mul (d r : ℕ) (a : ℤ) (P : ℤ[X]) :
    sectionPoly d r (C a * P) = C a * sectionPoly d r P := by
  induction P using Polynomial.induction_on' with
  | add A B x y => rw [mul_add,map_add,x,y,map_add,mul_add]
  | monomial n b =>
    rw [C_mul_monomial,section_monomial,section_monomial]
    split <;> simp only [C_mul_monomial,mul_zero]

theorem section_shift (l : 0 < d) (r : ℕ) (P : ℤ[X]) :
    sectionPoly d r (X ^ d * P) = X * sectionPoly d r P := by
  induction P using Polynomial.induction_on' with
  | add A B x y => rw [mul_add,map_add,x,y,map_add,mul_add]
  | monomial n b =>
    rw [X_pow_eq_monomial,monomial_mul_monomial,one_mul,section_monomial,section_monomial,
      Nat.add_comm d n, Nat.add_mod_right,Nat.add_div_right _ l]
    split <;> simp [X_mul_monomial]

/-- Reduction respects equality at a reciprocal half radical.
No unique-representation assumption on chosen polynomials is needed. -/
theorem section_eq (l : 0 < d) (e : p ^ d = 1 / 2)
    (a : aeval p F = aeval p P) (r : ℕ) :
    aeval (1 / 2 : ℝ) (sectionPoly d r F) = aeval (1 / 2 : ℝ) (sectionPoly d r P) := by
  have y : aeval p (radical 2 d) = 0 := by
    rw [radical,map_sub,map_one,map_mul,aeval_C,map_natCast,map_pow,aeval_X,e]
    norm_num
  obtain ⟨G,b⟩ := int_dvd (radical_irreducible Nat.prime_two l) y
    (show aeval p (F - P) = 0 by rw [map_sub,a,sub_self])
  rw [← sub_eq_zero,← map_sub,← map_sub,b,radical,sub_mul,one_mul,mul_assoc,
    map_sub,section_C_mul,section_shift l,map_sub,map_mul,aeval_C,map_mul,aeval_X]
  rw [map_natCast]
  push_cast
  ring

theorem eval_sections (l : 0 < d) (p : ℝ) (P : ℤ[X]) :
    aeval p P = ∑ r ∈ Finset.range d, p ^ r * aeval (p ^ d) (sectionPoly d r P) := by
  induction P using Polynomial.induction_on' with
  | add A B a b =>
    simp only [map_add,a,b,mul_add,Finset.sum_add_distrib]
  | monomial n a =>
    rw [Finset.sum_eq_single (n % d)]
    · simp only [section_monomial, ↓reduceIte]
      rw [aeval_monomial,aeval_monomial,
        ← pow_mul,mul_left_comm,← pow_add,Nat.mod_add_div]
    · intro j _ h
      simp [section_monomial,Ne.symm h]
    · simp [Nat.mod_lt n l]

end Rati.Condensation.Law.BitPoly
