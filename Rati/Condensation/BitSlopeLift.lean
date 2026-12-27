/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitCancel
import Mathlib.Tactic.LinearCombination

/-!
# Local constancy removes every higher derivative obstruction
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {A : Type} [CommRing A] [IsDomain A] {Q F G W V : A[X]} {r : ℕ}

/-- Differentiate W F = Q^(r + 1) V once and clear W. The quotient of
F' by Q^r is thereby controlled modulo one more power of Q. -/
theorem compare_slope (q : Q ≠ 0) (e : W * F = Q ^ (r + 1) * V)
    (g : derivative F = Q ^ r * G) :
    Q ∣ W ^ 2 * G - C ((r:A)+1) * derivative Q * (W * V) := by
  have d := congrArg derivative e
  rw [derivative_mul,derivative_mul,derivative_pow_succ,g] at d
  refine ⟨W * derivative V - derivative W * V, mul_left_cancel₀ (pow_ne_zero r q) ?_⟩
  rw [pow_succ] at e d
  linear_combination W * d - derivative W * e

variable [CharZero A] {x : A}

/-- Local vanishing along Q, with the multiplier normalized at x. -/
def VanishesAt (Q : A[X]) (x : A) (F : A[X]) : Prop :=
  ∃ W, eval x W = 1 ∧ Q ∣ W * F

theorem VanishesAt.raise {D : A} {U B : A[X]} (h : VanishesAt Q x F) (q : Q ≠ 0)
    (u : IsUnit (Q.coeff 0)) (d : D ≠ 0) (a : Q * U + derivative Q * B = C D)
    (g : Q ^ r ∣ derivative F) :
    VanishesAt (Q ^ (r + 1)) x F := by
  induction r with
  | zero => simpa using h
  | succ r ih =>
    obtain ⟨W,v,V,e⟩ := ih ((pow_dvd_pow _ (Nat.le_succ _)).trans g)
    obtain ⟨G,t⟩ := g
    rw [pow_succ,mul_assoc] at t
    have c := compare_slope q e t
    have z : Q ∣ W ^ 2 * (Q * G) := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
    have l := (dvd_sub_right z).mp c
    rw [mul_assoc (C _)] at l
    have p : (r:A) + 1 ≠ 0 := by exact_mod_cast (Nat.succ_ne_zero r)
    obtain ⟨H,b⟩ := cancel_slope u d a (cancel_constant u p l)
    refine ⟨W * W,by rw [eval_mul,v,one_mul],H,?_⟩
    rw [mul_assoc,e,mul_left_comm, b,pow_succ _ (r + 1),mul_assoc]

theorem VanishesAt.slope {D : A} {U B : A[X]} (h : VanishesAt Q x F) (q : Q ≠ 0)
    (u : IsUnit (Q.coeff 0)) (d : D ≠ 0) (a : Q * U + derivative Q * B = C D)
    (g : derivative F = Q ^ r * G) (v : eval x Q = 0) :
    ∃ y : A, eval x G = ((r:A)+1) * eval x (derivative Q) * y := by
  obtain ⟨W,b,V,e⟩ := h.raise q u d a (show Q ^ r ∣ derivative F from ⟨G,g⟩)
  obtain ⟨S,t⟩ := compare_slope q e g
  have c := congrArg (eval x) t
  simp only [eval_sub,eval_mul,eval_pow,eval_C,v,b,one_pow,one_mul,zero_mul,sub_eq_zero] at c
  exact ⟨_,c⟩

end Rati.Condensation.Law.BitPoly
