/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BitDiagonal
public import Rati.Condensation.BitRaise

/-!
# A single diagonal criterion for arbitrarily high orders
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.BitPoly
open Polynomial

variable {Q H P G : ℤ[X]} {p y : ℝ} {r : ℕ}

theorem Diagonal.can_raise (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) (h : Diagonal Q p P) (g : derivative P = Q ^ r * G) :
    CanRaise Q r G := by
  let f := algebraMap ℤ (biasRing p)
  obtain ⟨D,u,A,B,e⟩ := slope_multiple i z
  have b := congrArg (Polynomial.map f) e
  rw [Polynomial.map_add,Polynomial.map_mul,Polynomial.map_mul,← derivative_map,map_C] at b
  have c : IsUnit ((over p Q).coeff 0) := by
    rw [coeff_map,coeff_zero_eq_eval_zero]
    exact l.map f
  have q : over p Q ≠ 0 := fun v => c.ne_zero (by rw [v,coeff_zero])
  have d : f D ≠ 0 := by simpa [f] using u.ne'
  have v : derivative (over p P - C (atBias p P)) = over p Q ^ r * over p G := by
    unfold over
    rw [map_sub,derivative_C,sub_zero,derivative_map,g,Polynomial.map_mul,Polynomial.map_pow]
  obtain ⟨w,a⟩ := VanishesAt.slope h q c d b v (by rw [eval_over,atBias_zero z])
  obtain ⟨T,rfl⟩ := atBias_surjective p w
  unfold over at a
  rw [derivative_map,eval_over,eval_over] at a
  refine ⟨T,int_dvd i z ?_⟩
  have t : atBias p (G - C ((r:ℤ)+1) * derivative Q * T) = 0 := by
    rw [map_sub,map_mul,map_mul,a,sub_eq_zero]
    simp
  exact congrArg Subtype.val t

/-- Once a normalized multiplier exists, each representative with
r zeros in its derivative extends by one more order. -/
theorem Diagonal.all (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) (h : Diagonal Q p H) (r : ℕ) :
    ∃ P, Contact p (aeval p H) (r+1) P := by
  induction r with
  | zero => exact ⟨H,contact_of_slope (r := 0) z rfl (by simp)⟩
  | succ r ih =>
    obtain ⟨P,a⟩ := ih
    obtain ⟨v,G,g⟩ := (contact_iff i z).mp a
    rw [← v]
    exact (raise_iff i z g).mpr ((h.congr i z v).can_raise i z l g)

theorem diagonal_iff (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) :
    Diagonal Q p H ↔ ∀ r : ℕ, ∃ P, Contact p (aeval p H) (r+1) P :=
  ⟨fun h => h.all i z l,Diagonal.of_all i z⟩

/-- An entry in the repeatable subring, subject to the usual
positivity test. Both polynomials in this test are finite witnesses. -/
def RepeatValue (Q : ℤ[X]) (p y : ℝ) :=
  PositiveValue Q p y ∧ ∃ H : ℤ[X], aeval p H = y ∧ Diagonal Q p H

theorem repeat_value_iff (i : Irreducible Q) (z : aeval p Q = 0)
    (l : IsUnit (eval 0 Q)) :
    RepeatValue Q p y ↔ ∀ r : ℕ, OrderValue Q p r y := by
  constructor
  · rintro ⟨a,H,rfl,b⟩ r
    exact (order_value_iff i z).mpr ⟨a,b.all i z l r⟩
  intro h
  obtain ⟨H,v,_⟩ := (h 0).positive
  refine ⟨(h 0).positive,H,v,Diagonal.of_all i z (fun r => ?_)⟩
  rw [v]
  exact ((order_value_iff i z).mp (h r)).2

end Rati.Condensation.Law.BitPoly
