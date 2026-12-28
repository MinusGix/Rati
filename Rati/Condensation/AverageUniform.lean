/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.SignedRing
import Rati.Condensation.UniformImage

/-!
# Eliminate an auxiliary uniform alphabet by clearing a denominator

Sum an integer score over the whole extra input word. Every
original inspection is still allowed, so this costs only a
power of the alphabet size.
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal.Arithmetic
open Finset Function Rati.Learning

open Table
variable {E F : Type} [Fintype E] [Fintype F] {σ : Law E} {τ : Law F} {x : ℝ} {n r : ℕ}

theorem Realizes.average (a : τ.IsUniform)
    {f : (Fin n → E × F) → ℤ} (h : Realizes (σ.prod τ) r x f) :
    Realizes σ r ((Fintype.card F : ℝ) ^ n * x)
      (fun w => ∑ y : Fin n → F, f (fun i => (w i,y i))) := by
  have t := τ.nonempty
  let N := Fintype.card (Fin n → F)
  have p : (N : ℝ) ≠ 0 := by unfold N; positivity
  have d : (Fintype.card F : ℝ) ^ n = N := by
    simp [N]
  intro A l v u
  let G (z : Fin n → E × F) := ((f z : ℝ) - x) * v (Prod.fst ∘ z)
  have b : ((σ.prod τ).iid n).p.expect G = 0 :=
    h l (v ∘ word n Prod.fst) (u.word Prod.fst)
  rw [iid_pair_mean] at b
  rw [← mul_zero (N : ℝ),← b,← ProbDist.expect_const_mul]
  apply ProbDist.expect_congr
  intro w
  have e (y : Fin n → F) : G (fun i => (w i,y i)) =
      ((f (fun i => (w i,y i)) : ℝ) - x) * v w := rfl
  simp only [ProbDist.expect,(a.iid n).value,← mul_sum,d,e,Int.cast_sum]
  rw [mul_inv_cancel_left₀ p,← sum_mul,sum_sub_distrib,sum_const,card_univ,nsmul_eq_mul]

theorem Signed.average (a : Signed (σ.prod τ) r x) (t : τ.IsUniform) :
    ∃ n : ℕ, Signed σ r ((Fintype.card F : ℝ) ^ n * x) := by
  obtain ⟨n,f,v⟩ := a
  exact ⟨n,n,_,v.average t⟩

end Rati.Condensation.Law.Marginal.Arithmetic
