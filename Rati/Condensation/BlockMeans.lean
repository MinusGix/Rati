/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.RoundedResponse
import Rati.Condensation.PowerGrid

/-!
# From agreement on the virtual slots to exact conditional means

An inspected input can touch just one block. If a term differs
from the principal node outside all touched blocks, it has an
untouched factor with mean zero.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Consensus
open Finset Function

open Polynomial Rati.Learning
variable {σ : Law Bool} {Q : ℤ[X]} {n t r K N : ℕ} {ε : ℝ}

theorem word_mass (σ : Law Bool) (x : Input n) :
    ((σ.iid n).p x : ℂ) = mass (σ.p true) x := by
  have a : σ.p false = 1 - σ.p true := by
    have e := σ.p.sum_eq_one
    rw [Fintype.sum_bool] at e
    exact eq_sub_of_add_eq (add_comm _ _ |>.trans e)
  rw [iid_apply,Complex.ofReal_prod,mass]
  exact prod_congr rfl fun i _ => by cases x i <;> simp [coin,a]

theorem mean_re (σ : Law Bool) (u : Input n → ℂ) :
    (σ.iid n).p.expect (fun x => (u x).re) = (avg (σ.p true) u).re := by
  simp only [ProbDist.expect,avg,← word_mass,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero]

theorem tensor_update {V I W : Type} [Fintype V] [DecidableEq V] (u : W → I → ℂ)
    (x : V → W) (y : V → I) (j : V) (w : W) :
    tensor (u ∘ update x j w) y =
      (∏ v ∈ univ.erase j, u (x v) (y v)) * u w (y j) := by
  rw [tensor,← prod_erase_mul _ _ (mem_univ j),comp_apply,update_self]
  exact congrArg (· * u w (y j)) (prod_congr rfl fun v e => by
    rw [comp_apply,update_of_ne (ne_of_mem_erase e)])

theorem Block.term_mean (B : Block Q K N ε) (h : Bias Q (σ.p true))
    (y : Config Q t) (c : ℂ) (a : Tolerates r y h.main → c = 0) :
    OrthogonalBelow (σ.iid B.size) (r+1)
      (fun w : Slot t → Input B.size => (tensor (B.u ∘ w) y * c).re) := by
  intro A l v b
  by_cases e : ∀ j ∉ A, y j = h.main
  · simp only [a ⟨A,Nat.le_of_lt_succ l,e⟩,mul_zero,Complex.zero_re,zero_mul,
      ProbDist.expect_const]
  push Not at e
  obtain ⟨j,m,d⟩ := e
  apply b.zero_of_avg (fun _ => σ.iid B.size) m
  intro x
  let g := ∏ i ∈ univ.erase j, B.u (x i) (y i)
  have z : avg (σ.p true) (fun w => g * B.u w (y j) * c) = 0 := by
    have q : avg (σ.p true) (fun w => B.u w (y j)) = 0 := by
      simpa only [Bias.main_point,hit,ite_eq_right d.symm] using B.exact_rows.row h.main (y j)
    simp_rw [mul_comm g]
    rw [avg_mul,avg_mul,q,zero_mul,zero_mul]
  unfold Marginal.avg
  simp only [tensor_update]
  rw [mean_re,z,Complex.zero_re]

theorem Block.response_mean (B : Block Q K N ε) (h : Bias Q (σ.p true))
    {F : Config Q t → ℂ} {c : ℂ} (a : ∀ y, Tolerates r y h.main → F y = c) :
    OrthogonalBelow (σ.iid B.size) (r+1)
      (fun w : Slot t → Input B.size => (response (B.u ∘ w) F).re - c.re) := by
  have e (w : Slot t → Input B.size) :
      (response (B.u ∘ w) F).re - c.re =
        ∑ y, (tensor (B.u ∘ w) y * (F y - c)).re := by
    rw [← Complex.re_sum,← Complex.sub_re]
    exact congrArg Complex.re ((response_sub _ F (fun _ => c)).trans (by
      rw [response_const (u := B.u ∘ w) (fun _ => B.exact_rows.total _)] )).symm
  simp_rw [e]
  exact OrthogonalBelow.sum fun i _ => B.term_mean h i _ fun u => sub_eq_zero.mpr (a i u)

end Rati.Condensation.Law.Marginal.Consensus
