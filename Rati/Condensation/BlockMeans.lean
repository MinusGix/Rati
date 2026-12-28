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

section
variable {X I : Type} [Fintype X] [Fintype I] {μ : Law X} {u : X → I → ℂ} {o : I}

omit [Fintype I] in
theorem term_mean_of (m : ∀ i, i ≠ o → ∑ x, (μ.p x : ℂ) * u x i = 0)
    (y : Slot t → I) (c : ℂ) (a : Tolerates r y o → c = 0) :
    OrthogonalBelow μ (r+1) (fun w : Slot t → X => (tensor (u ∘ w) y * c).re) := by
  intro A l v b
  by_cases e : ∀ j ∉ A, y j = o
  · simp only [a ⟨A,Nat.le_of_lt_succ l,e⟩,mul_zero,Complex.zero_re,zero_mul,
      ProbDist.expect_const]
  push Not at e
  obtain ⟨j,k,d⟩ := e
  apply b.zero_of_avg (fun _ => μ) k
  intro x
  let g := ∏ i ∈ univ.erase j, u (x i) (y i)
  have z : ∑ w, (μ.p w : ℂ) * (g * u w (y j) * c) = 0 := by
    simp_rw [mul_comm g]
    rw [show (∑ w, (μ.p w : ℂ) * (u w (y j) * g * c)) =
        (∑ w, (μ.p w : ℂ) * u w (y j)) * g * c by simp only [sum_mul,mul_assoc],
      m _ d,zero_mul,zero_mul]
  unfold Marginal.avg
  simp only [tensor_update]
  simpa only [ProbDist.expect,Complex.re_sum,Complex.mul_re,Complex.ofReal_re,
    Complex.ofReal_im,zero_mul,sub_zero,Complex.zero_re] using! congrArg Complex.re z

theorem response_mean_of (b : ∀ x, ∑ i, u x i = 1)
    (m : ∀ i, i ≠ o → ∑ x, (μ.p x : ℂ) * u x i = 0)
    {F : (Slot t → I) → ℂ} {c : ℂ} (a : ∀ y, Tolerates r y o → F y = c) :
    OrthogonalBelow μ (r+1)
      (fun w : Slot t → X => (response (u ∘ w) F).re - c.re) := by
  have e (w : Slot t → X) :
      (response (u ∘ w) F).re - c.re =
        ∑ y, (tensor (u ∘ w) y * (F y - c)).re := by
    rw [← Complex.re_sum,← Complex.sub_re]
    exact congrArg Complex.re ((response_sub _ F (fun _ => c)).trans (by
      rw [response_const (u := u ∘ w) (fun _ => b _)] )).symm
  simp_rw [e]
  exact OrthogonalBelow.sum fun i _ => term_mean_of m i _ fun v => sub_eq_zero.mpr (a i v)

end

theorem Block.off (B : Block Q K N ε) (h : Bias Q (σ.p true)) (i : Node Q)
    (w : i ≠ h.main) : ∑ x, ((σ.iid B.size).p x : ℂ) * B.u x i = 0 := by
  simp only [word_mass]
  simpa only [avg,Bias.main_point,hit,ite_eq_right w.symm] using B.exact_rows.row h.main i

theorem Block.term_mean (B : Block Q K N ε) (h : Bias Q (σ.p true))
    (y : Config Q t) (c : ℂ) (a : Tolerates r y h.main → c = 0) :
    OrthogonalBelow (σ.iid B.size) (r+1)
      (fun w : Slot t → Input B.size => (tensor (B.u ∘ w) y * c).re) :=
  term_mean_of (B.off h) y c a

theorem Block.response_mean (B : Block Q K N ε) (h : Bias Q (σ.p true))
    {F : Config Q t → ℂ} {c : ℂ} (a : ∀ y, Tolerates r y h.main → F y = c) :
    OrthogonalBelow (σ.iid B.size) (r+1)
      (fun w : Slot t → Input B.size => (response (B.u ∘ w) F).re - c.re) :=
  response_mean_of B.exact_rows.total (B.off h) a

end Rati.Condensation.Law.Marginal.Consensus
