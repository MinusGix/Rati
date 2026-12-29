/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.StationaryBlocks

/-! # One more observation of a stationary source

KL against an IID reference increases by the divergence of
a conditional forecast from the reference. This increment
cannot decrease when one more symbol is available as context.
-/

noncomputable section
namespace Rati.Learning.RecordKL
open Real

variable {E : Type*} [Fintype E] {p : ProbDist E ℝ}
    {Q : (n : ℕ) → ProbDist (Fin n → E) ℝ} {n i j m k : ℕ}

def step (Q : (n : ℕ) → ProbDist (Fin n → E) ℝ) (p : ProbDist E ℝ) (w : Fin n → E) :=
  ∑ a, Q (n + 1) (prepend a w) * log (Q (n + 1) (prepend a w) / (p a * Q n w))

def increment (Q : (n : ℕ) → ProbDist (Fin n → E) ℝ) (p : ProbDist E ℝ) (n : ℕ) :=
  ∑ w : Fin n → E, step Q p w

theorem Stationary.chain (h : Stationary Q) (hp : ∀ a, 0 < p a) (n : ℕ) :
    klDiv (Q (n + 1)) (p.iid (n + 1)) =
      klDiv (Q n) (p.iid n) + increment Q p n := by
  rw [klDiv, sum_prepend, klDiv, increment, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun w _ => ?_
  rw [show Q n w * log (Q n w / p.iid n w) =
    (∑ a, Q (n + 1) (prepend a w)) * log (Q n w / p.iid n w) by rw [h.left]]
  rw [Finset.sum_mul, step, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun a _ => ?_
  by_cases ha : Q (n + 1) (prepend a w) = 0
  · simp only [ha, zero_mul, add_zero]
  have hu := (h.tail_pos w a ha).ne'
  have hv : 0 < p.iid n w := by
    rw [ProbDist.iid_apply]
    exact Finset.prod_pos fun _ _ => hp _
  rw [iid_prepend, log_div ha (mul_pos (hp a) hv).ne', log_mul (hp a).ne' hv.ne',
    log_div hu hv.ne', log_div ha (mul_ne_zero (hp a).ne' hu), log_mul (hp a).ne' hu]
  ring

theorem Stationary.step_le (h : Stationary Q) (hp : ∀ a, 0 < p a) (w : Fin n → E) :
    step Q p w ≤ ∑ b, step Q p (append w b) := by
  unfold step
  rw [Finset.sum_comm]
  refine Finset.sum_le_sum fun a _ => ?_
  have he : ∑ b, Q (n + 2) (prepend a (append w b)) = Q (n + 1) (prepend a w) := by
    simp only [prepend, append, Fin.cons_snoc_eq_snoc_cons]
    exact h.right _ _
  have hh := log_sum_ineq Finset.univ (fun b => Q (n + 2) (prepend a (append w b)))
    (fun b => p a * Q (n + 1) (append w b))
    (fun _ _ => (Q _).nonneg _) (fun _ _ => mul_nonneg (hp a).le ((Q _).nonneg _))
    (fun _ _ hu => (mul_pos (hp a) (h.tail_pos _ _ hu)).ne')
  rw [he, ← Finset.mul_sum, h.right] at hh
  exact hh

theorem Stationary.increment_mono (h : Stationary Q) (hp : ∀ a, 0 < p a) :
    Monotone (increment Q p) := by
  refine monotone_nat_of_le_succ fun n => ?_
  rw [increment, increment, sum_append]
  exact Finset.sum_le_sum fun w _ => h.step_le hp w

end Rati.Learning.RecordKL
