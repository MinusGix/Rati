/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.GridProjection

/-!
# A point indicator as a sum of bounded monomials

Multiplying by a fixed vanishing polynomial preserves its zeros
term by term, even if all the scalar coefficients are changed.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {p : ℝ} {t : ℕ}

abbrev Config (Q : ℤ[X]) (t : ℕ) := Slot t → Node Q
abbrev Powers (Q : ℤ[X]) (t : ℕ) := Slot t → Fin Q.natDegree

def powerTerm (k : Powers Q t) (y : Config Q t) := ∏ v, point Q (y v) ^ (k v).val

def lagrange (x : Config Q t) (k : Powers Q t) :=
  ∏ v, dual (point Q) 0 (x v) (k v)

theorem power_box (k : Powers Q t) :
    Box (point Q) (fun _ => Q.natDegree - 1) (powerTerm k) := by
  have b : (fun v => (k v).val) ≤ (fun _ => Q.natDegree - 1) :=
    fun v => Nat.le_sub_one_of_lt (k v).isLt
  have e : powerTerm k = monomial (point Q) 1 (fun v => (k v).val) := by
    funext y
    rw [monomial,Int.cast_one,one_mul,powerTerm]
  rw [e]
  exact Box.term 1 b

theorem basis_value (h : Bias Q p) (i j : Node Q) :
    ∑ k : Fin Q.natDegree, dual (point Q) 0 i k * point Q j ^ k.val = hit i j := by
  simp only [hit]
  simpa only [zero_add,mul_comm] using left_dual (node_inj Q) h.nonzero h.count 0 i j

theorem Bias.point_indicator (h : Bias Q p) (x y : Config Q t) :
    ∑ k, lagrange x k * powerTerm k y = hit x y := by
  simp only [lagrange,powerTerm,← prod_mul_distrib]
  rw [← Fintype.prod_sum (fun v (k : Fin Q.natDegree) =>
    dual (point Q) 0 (x v) k * point Q (y v) ^ k.val)]
  simp_rw [basis_value h]
  by_cases l : x = y
  · simp [hit,l]
  rw [hit,ite_eq_right l]
  obtain ⟨v,e⟩ := Function.ne_iff.mp l
  exact prod_eq_zero (mem_univ v) (by rw [hit,ite_eq_right e])

end Rati.Condensation.Law.Marginal.Consensus
