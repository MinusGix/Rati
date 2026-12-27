/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.SlotMoments
import Mathlib.Algebra.Polynomial.Inductions
import Mathlib.Tactic.Ring

/-!
# Integral reconstruction from a high window of powers

A unit constant coefficient lets us move every low power into
the last d powers, without dividing by the leading coefficient.
This is useful even when the bias is not an algebraic integer.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {Q : ℤ[X]} {p : ℝ} {k L : ℕ}

namespace Bias
variable (h : Bias Q p)
include h

theorem raise_one : ∃ c : Fin Q.natDegree → ℤ, ∀ i : Node Q,
    (1:ℂ) = point Q i * ∑ j, (c j : ℂ) * point Q i ^ j.val := by
  obtain ⟨b,e⟩ := isUnit_iff_dvd_one.mp h.left
  have l : Q.divX.natDegree < Q.natDegree := by
    rw [natDegree_divX_eq_natDegree_tsub_one]
    exact Nat.sub_lt h.pos Nat.one_pos
  refine ⟨fun j => -b * Q.divX.coeff j.val,fun i => ?_⟩
  have y := congrArg (aeval (point Q i)) Q.X_mul_divX_add
  rw [map_add,map_mul,aeval_X,aeval_C,coeff_zero_eq_eval_zero,node_root,
    aeval_eq_sum_range' l,← Fin.sum_univ_eq_sum_range] at y
  have a := congrArg (algebraMap ℤ ℂ) e
  rw [map_mul,map_one] at a
  simp only [zsmul_eq_mul,algebraMap_int_eq,Int.coe_castRingHom] at y a
  simp only [Int.cast_mul,Int.cast_neg,mul_assoc,← mul_sum]
  linear_combination a + (b:ℂ) * y

theorem lift_power (L : ℕ) (b : k < L + Q.natDegree) :
    ∃ a : Fin Q.natDegree → ℤ, ∀ i : Node Q,
      point Q i ^ k = ∑ j, (a j : ℂ) * point Q i ^ (L + j.val) := by
  induction L generalizing k with
  | zero =>
    let u : Fin Q.natDegree := ⟨k, by omega⟩
    refine ⟨fun j => if j = u then 1 else 0, fun i => ?_⟩
    simp [ite_mul,u]
  | succ L ih =>
    cases k with
    | succ k =>
      obtain ⟨a,w⟩ := ih (k := k) (by omega)
      refine ⟨a,fun i => ?_⟩
      rw [pow_succ,w,sum_mul]
      exact sum_congr rfl fun j _ => by rw [mul_assoc,← pow_succ,Nat.succ_add]
    | zero =>
      obtain ⟨c,r⟩ := h.raise_one
      choose A u using fun j : Fin Q.natDegree => ih (k := j.val) (by omega)
      refine ⟨fun j => ∑ k, c k * A k j, fun i => ?_⟩
      rw [pow_zero,r i,mul_sum]
      simp only [Int.cast_sum,Int.cast_mul,sum_mul]
      rw [sum_comm (s := univ) (t := univ)]
      refine sum_congr rfl fun k _ => ?_
      rw [u k i,mul_sum,mul_sum]
      refine sum_congr rfl fun j _ => ?_
      rw [Nat.succ_add,pow_succ]
      ring

theorem high_moment (L : ℕ) (b : k < L + Q.natDegree) :
    ∃ a : Fin Q.natDegree → ℤ, ∀ u : Node Q → ℂ,
      moment (point Q) u k = ∑ j, (a j : ℂ) * window (point Q) L u j := by
  obtain ⟨a,w⟩ := h.lift_power L b
  refine ⟨a,fun u => ?_⟩
  simp only [window,moment,mul_sum]
  rw [sum_comm (s := univ) (t := univ)]
  refine sum_congr rfl fun i _ => ?_
  rw [w i,mul_sum]
  exact sum_congr rfl fun j _ => mul_left_comm _ _ _

end Bias

end Rati.Condensation.Law.Marginal.Consensus
