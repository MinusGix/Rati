/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.PosteriorSelection

/-!
# Turning posterior score bounds into a message entropy lower bound

Use the largest density ratio on the selected positions. On all other
positions, keep the relative entropy. Both can be penalized by the
same function of the one-position posterior.
-/

noncomputable section
namespace Rati.Condensation.Law.Local
open Real Set Function Rati.Learning

variable {E F S : Type} [Fintype E] [Fintype F] {n r : ℕ}
    {μ : Law E} {ν : Law F} {z : F → Fin n → E} {s : F → S}
    {A : Finset (Fin n)} {i : Fin n}

variable [Nonempty E]

theorem Independent.entropy (a : Independent ν z s r) (b : A.card < r)
    (h : ν.Push (μ.iid n) z) (f : (E → ℝ) → ℝ) (u v C : ℝ)
    (m : ∀ q ∈ Seed.weights E, u ≤ mean μ q + C * f q)
    (p : ∀ q ∈ Seed.weights E, u + v ≤ peak μ q + C * f q) :
    n * u + A.card * v ≤ ν.H s + C * ∑ i, ν.p.expect (fun w => f (post ν z s w i)) := by
  have d (w) : (n:ℝ) * u + A.card * v ≤
      -log (ν.mass s (s w)) + C * ∑ i, f (post ν z s w i) := by
    have t (i : Fin n) : u + (if i ∈ A then v else 0) ≤
        (if i ∈ A then peak μ (post ν z s w i) else mean μ (post ν z s w i)) +
          C * f (post ν z s w i) := by
      have y := ν.posterior_simplex (fresh z i) s w
      by_cases e : i ∈ A
      · rw [ite_eq_left e,ite_eq_left e]
        exact p _ y
      rw [ite_eq_right e,ite_eq_right e,add_zero]
      exact m _ y
    have e := Finset.sum_le_sum (s := Finset.univ) (fun i _ => t i)
    rw [Finset.sum_add_distrib,Finset.sum_add_distrib,← Finset.mul_sum,
      ← Finset.sum_filter,Finset.filter_mem_eq_inter,Finset.univ_inter] at e
    simp only [Finset.sum_const,nsmul_eq_mul,Finset.card_univ,Fintype.card_fin] at e
    exact e.trans (add_le_add (a.surprise b h w) le_rfl)
  have j := ν.p.expect_mono d
  rw [ProbDist.expect_const,ProbDist.expect_add,ProbDist.expect_const_mul,← sum_expect] at j
  exact j

end Rati.Condensation.Law.Local
