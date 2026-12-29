/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/

module

public import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Triangular discrimination, one coordinate at a time

The term (u-v)²/(u+v) gives the gain from optimizing a quadratic
score. Its optimizer lies in [-1,1]. The formulas include outcomes
of probability zero and are homogeneous in the two weights.
-/

@[expose] public section
noncomputable section
namespace Rati.Math.Triangular
open Set Real

def term (u v : ℝ) := (u - v) ^ 2 / (u + v)

def vote (u v : ℝ) := (u - v) / (u + v)

def cost (s u v : ℝ) := u * (s ^ 2 - 2 * s) + v * (s ^ 2 + 2 * s)

variable {u v : ℝ}

theorem term_nonneg (hu : 0 ≤ u) (hv : 0 ≤ v) : 0 ≤ term u v :=
  div_nonneg (sq_nonneg _) (add_nonneg hu hv)

theorem term_comm (u v : ℝ) : term u v = term v u := by
  rw [term, term, add_comm, sub_sq_comm]

theorem term_self (u : ℝ) : term u u = 0 := by simp [term]

theorem term_scale (u v b : ℝ) : term (b*u) (b*v) = b * term u v := by
  by_cases h : b = 0
  · simp [h, term_self]
  rw [term, term, ← mul_sub, ← mul_add, mul_pow, sq b, mul_assoc, mul_div_mul_left _ _ h,
    mul_div_assoc]

theorem term_midpoint (u v s : ℝ) :
    term ((1 - s) * u + s * v) ((1 - s) * v + s * u) =
      (1 - 2 * s) ^ 2 * term u v := by
  unfold term
  rw [show (1 - s) * u + s * v + ((1 - s) * v + s * u) = u + v by ring,
    show (1 - s) * u + s * v - ((1 - s) * v + s * u) = (1 - 2 * s) * (u - v) by ring,
    mul_pow, mul_div_assoc]

theorem vote_mem (hu : 0 ≤ u) (hv : 0 ≤ v) : vote u v ∈ Icc (-1 : ℝ) 1 := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · simp [vote, ← h]
  exact ⟨(le_div_iff₀ h).mpr (by linarith), (div_le_iff₀ h).mpr (by linarith)⟩

theorem cost_exact (hu : 0 ≤ u) (hv : 0 ≤ v) (s : ℝ) :
    cost s u v = (u + v) * (s - vote u v) ^ 2 - term u v := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · rw [show u = 0 by linarith, show v = 0 by linarith]
    simp [cost, term_self]
  unfold cost vote term
  field_simp
  ring

theorem cost_lower (hu : 0 ≤ u) (hv : 0 ≤ v) (s : ℝ) :
    -term u v ≤ cost s u v := by
  rw [cost_exact hu hv]
  linarith only [mul_nonneg (add_nonneg hu hv) (sq_nonneg (s - vote u v))]

theorem cost_vote (hu : 0 ≤ u) (hv : 0 ≤ v) :
    cost (vote u v) u v = -term u v := by
  simp [cost_exact hu hv]

theorem cost_convex (hu : 0 ≤ u) (hv : 0 ≤ v)
    {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (he : a + b = 1) (s t : ℝ) :
    cost (a*s + b*t) u v ≤ a * cost s u v + b * cost t u v := by
  rw [show b = 1 - a by linarith] at hb ⊢
  unfold cost
  linarith only [mul_nonneg (mul_nonneg (mul_nonneg ha hb) (add_nonneg hu hv)) (sq_nonneg (s-t))]

theorem cost_linear (s u v u' v' a b : ℝ) :
    cost s (a*u + b*u') (a*v + b*v') = a * cost s u v + b * cost s u' v' := by
  unfold cost
  ring

theorem hellinger_le_term (hu : 0 ≤ u) (hv : 0 ≤ v) :
    u + v - 2 * √(u*v) ≤ term u v := by
  rcases (add_nonneg hu hv).eq_or_lt with h | h
  · rw [show u = 0 by linarith, show v = 0 by linarith]
    simp [term_self]
  have hs : 2 * √(u*v) ≤ u + v := by
    rw [sqrt_mul hu]
    linarith only [sq_nonneg (√u - √v), sq_sqrt hu, sq_sqrt hv]
  rw [term, le_div_iff₀ h]
  linarith only [mul_le_mul_of_nonneg_left hs (sqrt_nonneg (u*v)),
    sq_sqrt (mul_nonneg hu hv)]

end Rati.Math.Triangular
