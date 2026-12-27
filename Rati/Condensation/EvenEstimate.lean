/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PowerGrid

/-!
# Replacing even powers by estimates on a second block
-/

noncomputable section
namespace Rati.Condensation.Law.Marginal
open Real Set Function Rati.Learning

open Finset

variable {E : Type} [Fintype E] {μ : Law E} {m r s d b c : ℕ}
    {p z x y ε M : ℝ} {v : (Fin m → E) → ℝ}

theorem Estimate.mono (h : Estimate μ r b z ε v) (k : s ≤ r) (l : b ≤ c) (u : ε ≤ M) :
    Estimate μ s c z M v :=
  ⟨fun w => (h.grid w).mono l, fun w => (h.error w).trans u,
    h.exact_mean.mono (Nat.succ_le_succ k)⟩

theorem Estimate.shift (h : Estimate μ r b z ε v) (g : OnGrid b x) :
    Estimate μ r b (x + z) ε (fun w => x + v w) := by
  refine ⟨fun w => g.add (h.grid _),fun w => ?_,?_⟩
  · rw [add_sub_add_left_eq_sub]; exact h.error _
  simpa only [add_sub_add_left_eq_sub] using h.exact_mean

theorem Estimate.scale (h : Estimate μ r b z ε v) (g : OnGrid c x) :
    Estimate μ r (c+b) (x*z) (|x| * ε) (fun w => x*v w) := by
  refine ⟨fun w => g.mul (h.grid _),fun w => ?_,?_⟩
  · rw [← mul_sub, abs_mul]
    exact mul_le_mul_of_nonneg_left (h.error _) (abs_nonneg _)
  simpa only [mul_sub] using h.exact_mean.scale x

theorem Estimate.sum {I : Type} {A : Finset I} {a e : I → ℝ}
    {f : I → (Fin m → E) → ℝ} (h : ∀ i ∈ A, Estimate μ r b (a i) (e i) (f i)) :
    Estimate μ r b (∑ i ∈ A, a i) (∑ i ∈ A, e i) (fun w => ∑ i ∈ A, f i w) := by
  refine ⟨fun w => OnGrid.sum fun i l => (h i l).grid w,fun w => ?_,?_⟩
  · rw [← sum_sub_distrib]
    exact (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i l => (h i l).error w)
  simp only [← sum_sub_distrib]
  exact OrthogonalBelow.sum fun i l => (h i l).exact_mean

/-- Apply a linear rule for powers of the square to a sum of conjugate
evaluations. Neither the degree nor the number of summands multiplies
the number of input positions. -/
theorem SignedEvaluations.replace (h : SignedEvaluations p d b M x y)
    {v : ℕ → (Fin m → E) → ℝ} (u : 0 ≤ ε)
    (q : ∀ j ≤ d, Estimate μ r c ((p ^ 2) ^ j) ε (v j)) :
    ∃ w : (Fin m → E) → ℝ, Estimate μ r (b+c) (x+y) (2*M*ε) w := by
  obtain ⟨I,_,a,j,g,l,t,rfl,rfl⟩ := h
  have term (i : I) :
      ∃ w : (Fin m → E) → ℝ, Estimate μ r (b+c) (a i*p^j i + a i*(-p)^j i)
        ((|a i|+|a i|)*ε) w := by
    rcases Nat.even_or_odd (j i) with e|e
    · rw [e.neg_pow,← add_mul]
      obtain ⟨k,o⟩ := e
      have m := l i
      rw [o] at m
      rw [o,← two_mul k,pow_mul]
      have f := (q k (by omega)).scale ((g i).add (g i))
      exact ⟨_, f.mono le_rfl le_rfl (mul_le_mul_of_nonneg_right (abs_add_le _ _) u)⟩
    rw [e.neg_pow,mul_neg,add_neg_cancel]
    exact ⟨_, Estimate.const .zero _ (by positivity)⟩
  choose v a' using term
  rw [← sum_add_distrib]
  refine ⟨_, (Estimate.sum (r := r) (A := univ) (fun i _ => a' i)).mono le_rfl le_rfl ?_⟩
  rw [← sum_mul,sum_add_distrib,← two_mul]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left t (by norm_num)) u

end Rati.Condensation.Law.Marginal
