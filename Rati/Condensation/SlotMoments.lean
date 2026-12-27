/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Condensation.BiasRoots
import Mathlib.Tactic.Ring

/-!
# Consecutive moments give coordinates on the roots

For d distinct nonzero nodes, any d consecutive moments determine
all the weights. A shift in the exponents just rescales the columns.
-/

@[expose] public section
noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial
variable {I : Type} [Fintype I] [DecidableEq I] {z : I → ℂ} {d : ℕ}

def moment (z u : I → ℂ) (n : ℕ) := ∑ i, u i * (z i) ^ n

def window (z : I → ℂ) (L : ℕ) (u : I → ℂ) (j : Fin d) := moment z u (L + j.val)

def dual (z : I → ℂ) (L : ℕ) (i : I) (j : Fin d) : ℂ :=
  (Lagrange.basis univ z i).coeff j.val / z i ^ L

def recover (z : I → ℂ) (L : ℕ) (v : Fin d → ℂ) (i : I) := ∑ j, v j * dual z L i j

variable (h : Injective z) (p : ∀ i, z i ≠ 0) (e : Fintype.card I = d)

include h p e

theorem left_dual (L : ℕ) (i k : I) :
    ∑ j : Fin d, z k ^ (L + j.val) * dual z L i j = if i = k then 1 else 0 := by
  let f := Lagrange.basis univ z i
  have g : f.degree < (d:WithBot ℕ) := by
    have a := Lagrange.degree_basis (h.injOn (s := (univ : Finset I))) (mem_univ i)
    have b : 0 < d := e ▸ Fintype.card_pos_iff.mpr ⟨i⟩
    rw [card_univ,e] at a
    unfold f
    rw [a]
    exact_mod_cast Nat.sub_lt b Nat.one_pos
  have l : f.natDegree < d := by
    by_cases v : f = 0
    · rw [v,natDegree_zero,← e]
      exact Fintype.card_pos_iff.mpr ⟨i⟩
    rw [degree_eq_natDegree v] at g
    exact_mod_cast g
  have a : eval (z k) f = if i = k then 1 else 0 := by
    by_cases y : i = k
    · subst k
      rw [ite_eq_left rfl]
      exact Lagrange.eval_basis_self h.injOn (mem_univ i)
    rw [ite_eq_right y]
    exact Lagrange.eval_basis_of_ne y (mem_univ k)
  rw [eval_eq_sum_range' l,← Fin.sum_univ_eq_sum_range] at a
  calc
    _ = (∑ j : Fin d, f.coeff j.val * z k ^ j.val) * (z k ^ L / z i ^ L) := by
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [dual,pow_add]
      unfold f
      ring
    _ = _ := by rw [a]; split <;> simp_all

theorem recover_window (L : ℕ) (u : I → ℂ) : recover z L (window (d := d) z L u) = u := by
  funext i
  simp only [recover,window,moment,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,left_dual h p e]
  simp

theorem right_dual (L : ℕ) (j k : Fin d) :
    ∑ i, dual z L i j * z i ^ (L + k.val) = if j = k then 1 else 0 := by
  have l : (X ^ k.val : ℂ[X]).degree < ↑(univ : Finset I).card := by
    rw [degree_X_pow,card_univ,e]
    exact_mod_cast k.isLt
  have g := congrArg (fun P : ℂ[X] => P.coeff j.val) (Lagrange.eq_interpolate h.injOn l)
  simp only [Lagrange.interpolate_apply,finsetSum_coeff,coeff_C_mul,eval_pow,eval_X,
    coeff_X_pow,Fin.val_inj] at g
  refine (sum_congr rfl (fun i _ => ?_)).trans g.symm
  rw [dual,pow_add,div_mul_eq_mul_div,div_eq_iff (pow_ne_zero _ (p i))]
  ring

theorem window_recover (L : ℕ) (v : Fin d → ℂ) : window z L (recover z L v) = v := by
  funext k
  simp only [recover,window,moment,sum_mul,mul_assoc]
  rw [sum_comm]
  simp_rw [← mul_sum,right_dual h p e]
  simp

end Rati.Condensation.Law.Marginal.Consensus
