/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Condensation.ParityContrast

/-!
# Exponential tail for a competing bit assignment

One event pays for its true error and any excess of its measured
score over that of the latent labels. The rule is fixed here.
-/

noncomputable section
namespace Rati.Condensation.NoisyParity.Refined.Fit
open Real Set TwoReader Masks Words Law Rati.Learning

variable {E X : Type} [Fintype E] {n : Noise} {μ : Law E} {x : Bool → E → X}
  {b : E → Bool × Bool}
  {a : E → Bool × Bool} {N : ℕ} [NeZero N]

def decay (N : ℕ) (ρ t : ℝ) := exp (-(N : ℝ) * ρ^2 * t / 256)

theorem decay_pos (N : ℕ) (ρ t : ℝ) : 0 < decay N ρ t := exp_pos _

theorem decay_anti (N : ℕ) (ρ : ℝ) : Antitone (decay N ρ) := by
  intro u v h
  rw [decay,decay,exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left h (show (0 : ℝ) ≤ N*ρ^2 by positivity)]

theorem deviation (e : Experiment n μ x b) {ρ : ℝ} (hr : ρ ∈ Icc (0 : ℝ) 1)
    (h : ρ * errors μ b a ≤ cov μ.p b - cov μ.p a) (N : ℕ) [NeZero N] (t : ℝ) :
    (μ.iid N).chance (fun w =>
      ρ * (t - errors μ b a) / 4 ≤
        (empirical w).expect (contrast b a (μ.p.expect (test a true)) ρ)) ≤
      decay N ρ t := by
  have hm := mean_unit μ.p (f := test a true) (fun w => (unit a true w).le)
  have ht : 0 ≤ ρ / 64 := div_nonneg hr.1 (by norm_num)
  have mg := μ.moment _ ht (fun w => by
    rw [abs_mul,abs_of_nonneg ht]
    linarith only [hr.2,mul_le_mul_of_nonneg_left (contrast_unit hm hr b a w) ht])
    (contrast_mean e a ρ h) (contrast_second μ hm hr b a)
  refine (μ.exponential_tail N _ ht mg _).trans ?_
  rw [decay,exp_le_exp]
  linarith only [mul_nonneg (show (0 : ℝ) ≤ N*ρ^2 by positivity) (errors_pos μ b a)]

theorem marginal (μ : Law E) (N : ℕ) [NeZero N] {ρ t : ℝ}
    (hr : ρ ∈ Icc (0 : ℝ) 1) (ht : t ≤ 1) (a : E → Bool × Bool) (i : Bool) :
    (μ.iid N).chance (fun w =>
      ρ / 8 ≤ |(empirical w).expect (test a i) - μ.p.expect (test a i)|) ≤
        2 * decay N ρ t := by
  refine (μ.mean_tail N (fun w => (unit a i w).le)
    (show ρ / 8 ∈ Icc (0 : ℝ) 1 by constructor <;> linarith only [hr.1,hr.2])).trans ?_
  refine mul_le_mul_of_nonneg_left (le_trans ?_ (decay_anti N ρ ht)) (by norm_num)
  rw [decay,exp_le_exp]
  exact le_of_eq (by ring)

/-- The population penalty and empirical advantage can be controlled
together, even for a candidate allowed to lose by a small tolerance. -/
theorem compete (e : Experiment n μ x b) {ρ : ℝ} (hr : ρ ∈ Icc (0 : ℝ) 1)
    (h : ρ * errors μ b a ≤ cov μ.p b - cov μ.p a)
    (N : ℕ) [NeZero N] {t : ℝ} (ht : t ≤ 1) :
    (μ.iid N).chance (fun w =>
      ρ * t ≤ ρ * errors μ b a + 4 * (cov (empirical w) a - cov (empirical w) b)) ≤
      5 * decay N ρ t := by
  have r := add_le_add (deviation e hr h N t)
    (add_le_add (marginal μ N hr ht a true) (marginal μ N hr ht b false))
  rw [show 5 * decay N ρ t = decay N ρ t + (2 * decay N ρ t + 2 * decay N ρ t) by ring]
  refine le_trans ?_ r
  refine le_trans ?_ (le_trans ((μ.iid N).chance_or _ _) (add_le_add le_rfl
    ((μ.iid N).chance_or _ _)))
  apply chance_mono
  intro w high
  by_cases right : ρ / 8 ≤ |(empirical w).expect (test a true) - μ.p.expect (test a true)|
  · exact Or.inr (Or.inl right)
  by_cases left : ρ / 8 ≤ |(empirical w).expect (test b false) - μ.p.expect (test b false)|
  · exact Or.inr (Or.inr left)
  rw [balanced e false,sub_zero] at left
  exact Or.inl (le_trans (by linarith only [high])
    (compare (empirical w) (not_le.mp right).le (not_le.mp left).le))

end Rati.Condensation.NoisyParity.Refined.Fit
