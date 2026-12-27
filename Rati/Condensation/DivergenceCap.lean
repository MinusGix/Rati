/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.DivergenceQuadratic
import Rati.Condensation.PeakSum

/-!
# Surprise of a capped distribution relative to a reference law

If αQ ≤ μ pointwise and a unit window near −log α has small
mass under P, the conditional entropy slack and D(Q‖P) cannot
both be small. The window is exponentially tapered.
-/

noncomputable section
namespace Rati.Condensation.Law.Relative
open Real Set Rati.Learning

variable {α k x y z : ℝ}

def taper (t : ℝ) := exp (-|t|)

private theorem scaled_exp (u : 0 < k) (b : 0 < y) (a : 0 < x) (t : ℝ) :
    x * (log k + log y - log x - |t| + 1) ≤ k * (y * taper t) := by
  refine (mul_le_mul_of_nonneg_left (add_one_le_exp _) a.le).trans_eq ?_
  rw [exp_sub,exp_sub,exp_add,exp_log u,exp_log b,exp_log a,taper,exp_neg]
  field_simp

private theorem scalar (h : α * x ≤ z) (a : 0 ≤ x) (b : 0 < y)
    (v : 0 < α) (u : 0 < k) :
    x * (log k + log α) + remainder x z ≤
      2 * remainder x y + z + k * (y * taper (log α + log y - log z)) := by
  rcases a.eq_or_lt with e|e
  · rw [← e]
    simp only [remainder,zero_mul,sub_zero,zero_add]
    unfold taper
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_left (by positivity)) (by positivity)
  have r := scaled_exp u b e (log α + log y - log z)
  have g := log_le_log (mul_pos v e) h
  rw [log_mul v.ne' e.ne'] at g
  have s := log_le_sub_one_of_pos (div_pos b e)
  rw [log_div b.ne' e.ne',le_sub_iff_add_le,le_div_iff₀ e] at s
  unfold remainder
  rcases le_total 0 (log α + log y - log z) with j|j
  · rw [abs_of_nonneg j] at r
    linarith only [r,mul_le_mul_of_nonneg_left g e.le,s,e]
  rw [abs_of_nonpos j] at r
  linarith only [r,b]

variable {E : Type} [Fintype E] {P μ : Law E} {Q : E → ℝ}

def windowMass (P μ : Law E) (α : ℝ) :=
  P.p.expect (fun i => taper (log α + log (P.p i) - log (μ.p i)))

theorem capped (h : ∀ i, α * Q i ≤ μ.p i) (a : ∀ i, 0 ≤ Q i) (m : ∑ i, Q i = 1)
    (v : 0 < α) (u : 0 < k) (w : k * windowMass P μ α ≤ 1) :
    log k + log α + divergence Q μ.p.prob ≤ 2 * divergence Q P.p.prob + 2 := by
  have l := Finset.sum_le_sum (s := Finset.univ) fun i _ =>
    scalar (h i) (a i) (P.pos i) v u
  simp only [Finset.sum_add_distrib,← Finset.sum_mul,← Finset.mul_sum,m,
    μ.p.sum_eq_one,one_mul] at l
  unfold windowMass ProbDist.expect at w
  unfold divergence
  linarith only [l,w]

theorem taper_le (t : ℝ) :
    taper t ≤ Marginal.kernel t + Marginal.kernel (-t) := by
  unfold taper Marginal.kernel
  rcases le_total 0 t with h|h
  · rw [abs_of_nonneg h]
    exact le_add_of_le_of_nonneg (le_mul_of_one_le_left (exp_pos _).le
      (le_max_of_le_left (le_add_of_nonneg_right h)))
      (mul_nonneg (le_max_right _ _) (exp_pos _).le)
  rw [abs_of_nonpos h]
  exact le_add_of_nonneg_of_le (mul_nonneg (le_max_right _ _) (exp_pos _).le)
    (le_mul_of_one_le_left (exp_pos _).le (le_max_of_le_left (by linarith only [h])))

end Rati.Condensation.Law.Relative
