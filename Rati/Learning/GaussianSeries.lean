/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue

/-! # Alternating polynomial bounds for Gaussian integrals

If u ≥ 0 solves u(x) = c x^k - ∫₀ˣ t u(t) dt, the integral operator reverses
order on the positive half-line. Iteration starting at zero alternately gives
global lower and upper bounds for u and its integral, at any truncation order.
The cases k = 0 and k = 1 include the Gaussian density and Dawson's integral.
-/

noncomputable section
namespace Rati.Learning.GaussianSeries
open Set

variable {k n : ℕ} {c x : ℝ} {u F : ℝ → ℝ}

theorem nonneg_of_deriv (h₀ : 0 ≤ F 0)
    (hd : ∀ t ≥ 0, ∃ d, HasDerivAt F d t ∧ 0 ≤ d) (hx : 0 ≤ x) : 0 ≤ F x := by
  have h : DifferentiableOn ℝ F (Ici 0) := by
    intro t ht
    obtain ⟨_, h, _⟩ := hd t ht
    exact h.differentiableAt.differentiableWithinAt
  refine h₀.trans (monotoneOn_of_deriv_nonneg (convex_Ici 0) h.continuousOn
    (h.mono interior_subset) ?_ self_mem_Ici hx hx)
  intro t ht
  obtain ⟨_, h, hd⟩ := hd t (interior_subset ht)
  rwa [h.deriv]

def coeff (k : ℕ) (c : ℝ) : ℕ → ℝ
  | 0 => c
  | n + 1 => -coeff k c n / (↑(k + 2 * n) + 2)

def poly (k : ℕ) (c : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t => poly k c n t + coeff k c n * t ^ (k + 2 * n)

def primitive (k : ℕ) (c : ℝ) : ℕ → ℝ → ℝ
  | 0, _ => 0
  | n + 1, t =>
    primitive k c n t + coeff k c n / (↑(k + 2 * n) + 1) * t ^ (k + 2 * n + 1)

private theorem term (a : ℝ) (m : ℕ) (t : ℝ) :
    HasDerivAt (fun x => a / (↑m + 1) * x ^ (m + 1)) (a * t ^ m) t := by
  convert (((hasDerivAt_id' t).pow (m + 1)).const_mul (a / (↑m + 1))) using 1
  simp only [Nat.cast_add_one, Nat.add_sub_cancel, mul_one]
  field_simp

theorem derivative (k n : ℕ) (c t : ℝ) :
    HasDerivAt (primitive k c n) (poly k c n t) t := by
  induction n with
  | zero => exact hasDerivAt_const _ _
  | succ n ih => exact ih.add (term _ _ _)

private theorem step (k n : ℕ) (c t : ℝ) :
    HasDerivAt (fun x => c * x ^ k - poly k c (n + 1) x) (t * poly k c n t) t := by
  induction n with
  | zero =>
    simp only [poly, coeff, mul_zero, add_zero, zero_add, sub_self]
    exact hasDerivAt_const _ _
  | succ n ih =>
    have hd := term (-coeff k c n) (k + 2 * n + 1) t
    have he : (↑(k + 2 * n + 1 : ℕ) : ℝ) + 1 = ↑(k + 2 * n) + 2 := by push_cast; ring
    rw [he] at hd
    change HasDerivAt (fun x => c * x ^ k - (poly k c (n + 1) x +
      coeff k c (n + 1) * x ^ (k + 2 * (n + 1)))) (t * poly k c (n + 1) t) t
    simp only [coeff, ← sub_sub, show k + 2 * (n + 1) = k + 2 * n + 2 by omega]
    convert ih.sub hd using 1
    rw [poly]
    ring

private theorem zero_poly (k n : ℕ) (c : ℝ) :
    poly k c (n + 1) 0 = c * (0 : ℝ) ^ k := by
  induction n with
  | zero => simp [poly, coeff]
  | succ n ih => rw [poly, ih, zero_pow (show k + 2 * (n + 1) ≠ 0 by omega), mul_zero, add_zero]

private theorem zero_primitive (k n : ℕ) (c : ℝ) : primitive k c n 0 = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [primitive, ih, zero_pow (by omega), mul_zero, add_zero]

structure Solves (k : ℕ) (c : ℝ) (u : ℝ → ℝ) : Prop where
  init : u 0 = c * (0 : ℝ) ^ k
  nonneg : ∀ x ≥ 0, 0 ≤ u x
  deriv : ∀ x ≥ 0, HasDerivAt (fun t => c * t ^ k - u t) (x * u x) x

theorem Solves.error (h : Solves k c u) (n : ℕ) (hx : 0 ≤ x) :
    0 ≤ (-1 : ℝ) ^ n * (u x - poly k c n x) := by
  induction n generalizing x with
  | zero => simpa only [pow_zero, one_mul, poly, sub_zero] using h.nonneg x hx
  | succ n ih =>
    refine nonneg_of_deriv (F := fun t => (-1 : ℝ) ^ (n + 1) * (u t - poly k c (n + 1) t))
      (by rw [h.init, zero_poly, sub_self, mul_zero]) ?_ hx
    intro t ht
    refine ⟨t * ((-1 : ℝ) ^ n * (u t - poly k c n t)), ?_,
      mul_nonneg ht (ih ht)⟩
    have hd := ((h.deriv t ht).sub (step k n c t)).const_mul ((-1 : ℝ) ^ n)
    convert hd using 1
    · ext y
      simp only [Pi.sub_apply, pow_succ (-1 : ℝ) n]
      ring
    ring

theorem Solves.integral_error (h : Solves k c u) (hi : F 0 = 0)
    (hd : ∀ t ≥ 0, HasDerivAt F (u t) t) (n : ℕ) (hx : 0 ≤ x) :
    0 ≤ (-1 : ℝ) ^ n * (F x - primitive k c n x) := by
  refine nonneg_of_deriv (F := fun t => (-1 : ℝ) ^ n * (F t - primitive k c n t))
    (by rw [hi, zero_primitive, sub_self, mul_zero]) ?_ hx
  exact fun t ht => ⟨_, ((hd t ht).sub (derivative k n c t)).const_mul _, h.error n ht⟩

theorem Solves.bounds (h : Solves k c u) (hi : F 0 = 0)
    (hd : ∀ t ≥ 0, HasDerivAt F (u t) t) (n : ℕ) (hx : 0 ≤ x) :
    F x ∈ Icc (primitive k c (2 * n) x) (primitive k c (2 * n + 1) x) := by
  have hl := h.integral_error hi hd (2 * n) hx
  have hu := h.integral_error hi hd (2 * n + 1) hx
  rw [pow_succ] at hu
  rw [pow_mul, neg_one_sq, one_pow, one_mul, sub_nonneg] at hl
  rw [pow_mul, neg_one_sq, one_pow, one_mul, neg_one_mul, neg_sub, sub_nonneg] at hu
  exact ⟨hl, hu⟩

end Rati.Learning.GaussianSeries
