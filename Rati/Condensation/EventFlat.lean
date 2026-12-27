/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.EventLine

/-!
# Probabilities of events insensitive to small sets of coordinates

Along a line through a point mass an event probability has
a zero or one endpoint. Its difference from the actual
probability has one more order of vanishing than the number
of tested coordinates.
-/

noncomputable section
namespace Rati.Condensation.Law
open Real Set Rati.Learning

open Polynomial Marginal Flat
variable {E R : Type} [Fintype E] [CommRing R]
    {μ : Law E} {a : E} {b : E → R} {q t : ℝ} {n r : ℕ}

open Classical in
/-- A line through a point mass on which the given law occurs at t.
Coefficients may lie in a smaller ring than the parameter. -/
structure OnLine (μ : Law E) (φ : R →+* ℝ) (a : E) (b : E → R) (t : ℝ) : Prop where
  total : ∑ e, b e = 0
  prob : ∀ e, μ.p e = (if e = a then 1 else 0) + φ (b e) * t

variable {φ : R →+* ℝ}

theorem OnLine.map_line (h : μ.OnLine φ a b t) (e : E) :
    (line a b e).map φ = C (μ.p e) + C (φ (b e)) * (X - C t) := by
  classical
  rw [line, h.prob]
  split <;> simp <;> ring

theorem Marginal.Centered.event_dvd {f : (Fin n → E) → Bool}
    (g : Centered (fun _ => μ) r (fun w => (if f w then 1 else 0) - q))
    (h : μ.OnLine φ a b t) :
    (X - C t) ^ (r + 1) ∣ (event (line a b) f).map φ - C q := by
  let w := fun e => (line a b e).map φ
  have l : ∑ i, w i = 1 := by
    rw [show ∑ i, w i = (∑ i, line a b i).map φ from (Polynomial.map_sum _ _ _).symm,
      sum_line a h.total, Polynomial.map_one]
  have d : (X - C t) ^ (r + 1) ∣
      ∑ v : Fin n → E, C ((if f v then 1 else 0) - q) * ∏ i, w (v i) := by
    unfold w
    simp_rw [h.map_line]
    exact expand_centered g (φ ∘ b) (X - C t)
  rw [map_event]
  change _ ∣ event w f - C q
  rw [event, ← mul_one (C q), ← sum_words l n, Finset.mul_sum, ← Finset.sum_sub_distrib]
  convert d using 1
  refine Finset.sum_congr rfl fun v _ => ?_
  split <;> simp [sub_mul]

theorem IsolatedEvent.polynomial (u : μ.IsolatedEvent n r q) (h : μ.OnLine φ a b t) :
    ∃ p : R[X], p.natDegree ≤ n ∧ (eval 0 p = 0 ∨ eval 0 p = 1) ∧
      (X - C t) ^ (r + 1) ∣ p.map φ - C q := by
  obtain ⟨f, g⟩ := u
  refine ⟨event (line a b) f, event_degree a b f, ?_, g.event_dvd h⟩
  rw [event_zero]
  split <;> simp

end Rati.Condensation.Law
