/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.EventFlat

/-!
# The algebraic cost of independence from small coordinate sets
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Polynomial Flat
variable {E R K : Type} [Fintype E] [CommRing R] [Field K] [CharZero K] [Algebra K ℝ]
    {μ : Law E} {a : E} {q t : ℝ} {n r : ℕ}

theorem IsolatedEvent.nonconstant {b : E → R} {φ : R →+* ℝ}
    (u : μ.IsolatedEvent n r q) (h : μ.OnLine φ a b t) (l : q ∈ Ioo (0 : ℝ) 1) :
    ∃ p : R[X], p.natDegree ≤ n ∧ p.natDegree ≠ 0 ∧ eval t (p.map φ) = q ∧
      (X - C t) ^ (r + 1) ∣ p.map φ - C q := by
  obtain ⟨p, m, i, e⟩ := u.polynomial h
  have b := dvd_iff_isRoot.mp ((dvd_pow_self _ (Nat.succ_pos r).ne').trans e)
  rw [IsRoot.def, eval_sub, eval_C, sub_eq_zero] at b
  refine ⟨p, m, fun c => ?_, b, e⟩
  have y : q = φ (eval 0 p) := by
    rw [← b, eq_C_of_natDegree_eq_zero c]
    simp
  rcases i with i | i
  · rw [i, map_zero] at y
    exact l.1.ne y.symm
  rw [i, map_one] at y
  exact l.2.ne y

variable {b : E → K}

theorem IsolatedEvent.degree (u : μ.IsolatedEvent n r q)
    (h : μ.OnLine (algebraMap K ℝ) a b t) (l : q ∈ Ioo (0 : ℝ) 1) (i : 0 < r) :
    IsAlgebraic K t ∧ r * (minpoly K t).natDegree < n := by
  obtain ⟨_, m, v, _, e⟩ := u.nonconstant h l
  have w := flat_bound v i e
  exact ⟨w.1, w.2.trans_le m⟩

/-- For target probabilities in the base field one can use
the probability polynomial directly, saving a derivative. -/
theorem IsolatedEvent.degree_of_mem (u : μ.IsolatedEvent n r q)
    (h : μ.OnLine (algebraMap K ℝ) a b t) (l : q ∈ Ioo (0 : ℝ) 1)
    (s : ∃ x, algebraMap K ℝ x = q) :
    IsAlgebraic K t ∧ (r + 1) * (minpoly K t).natDegree ≤ n := by
  obtain ⟨p, m, v, _, e⟩ := u.nonconstant h l
  obtain ⟨x, rfl⟩ := s
  have k : p - C x ≠ 0 := fun a => v (by rw [sub_eq_zero.mp a, natDegree_C])
  rw [← map_C, ← Polynomial.map_sub] at e
  have w := degree_bound k (Nat.succ_pos r) e
  exact ⟨w.1, w.2.trans ((natDegree_sub_le _ _).trans (max_le m (by simp)))⟩

end Rati.Condensation.Law
