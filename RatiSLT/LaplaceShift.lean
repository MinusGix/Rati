/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Uniform

/-!
# A Laplace scale at an exponentially shifted argument

For λ > 0 and A large, s ↦ (A exp s)^(-λ) log(A exp s)^(m-1)
can be bounded above and below relative to its value at zero by
exponentials in s. Both estimates hold on the whole half line.
-/

noncomputable section
namespace Rati.SLT

open SingularLearningTheory Filter

theorem log_laplaceScale {A : ℝ} (l m : ℝ) (hA : 1 < A) :
    Real.log (laplaceScale l m A) = -l * Real.log A + (m-1) * Real.log (Real.log A) := by
  have hp := zero_lt_one.trans hA
  have hq := Real.log_pos hA
  rw [laplaceScale, Real.log_mul (by positivity) (by positivity),
    Real.log_rpow hp, Real.log_rpow hq]

private theorem log_shift {A s l m : ℝ} (hA : 1 < A) (hs : 0 ≤ s)
    (hl : |m - 1| ≤ l / 2 * Real.log A) :
    |(m-1) * (Real.log (Real.log A + s) - Real.log (Real.log A))| ≤ l / 2 * s := by
  have hp := Real.log_pos hA
  rw [abs_mul, abs_of_nonneg (sub_nonneg.mpr (Real.log_le_log hp (le_add_of_nonneg_right hs)))]
  have he : Real.log (Real.log A + s) - Real.log (Real.log A) ≤ s / Real.log A := by
    rw [← Real.log_div (by positivity) hp.ne']
    refine (Real.log_le_sub_one_of_pos (by positivity)).trans_eq ?_
    field_simp
    ring
  refine (mul_le_mul_of_nonneg_left he (abs_nonneg _)).trans ?_
  refine (mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ s / Real.log A)).trans_eq ?_
  field_simp

theorem laplaceScale_shift {l m : ℝ} (hl : 0 < l) :
    ∀ᶠ A in atTop, ∀ s : ℝ, 0 ≤ s →
      laplaceScale l m A * Real.exp (-(3*l/2) * s) ≤ laplaceScale l m (A * Real.exp s) ∧
      laplaceScale l m (A * Real.exp s) ≤ laplaceScale l m A * Real.exp (-(l/2) * s) := by
  have ht : Tendsto (fun A => l / 2 * Real.log A) atTop atTop :=
    Real.tendsto_log_atTop.const_mul_atTop (by positivity)
  filter_upwards [ht.eventually (eventually_ge_atTop |m - 1|), eventually_gt_atTop 1]
    with A h hA
  intro s hs
  have hu : 1 < A * Real.exp s := hA.trans_le
    (le_mul_of_one_le_right (by linarith) (Real.one_le_exp hs))
  have hp := laplaceScale_pos (lam := l) (theta := m) hA
  have hq := laplaceScale_pos (lam := l) (theta := m) hu
  obtain ⟨h₁, h₂⟩ := abs_le.mp (log_shift hA hs h)
  rw [← Real.log_le_log_iff (mul_pos hp (Real.exp_pos _)) hq,
    ← Real.log_le_log_iff hq (mul_pos hp (Real.exp_pos _)),
    Real.log_mul hp.ne' (Real.exp_pos _).ne', Real.log_mul hp.ne' (Real.exp_pos _).ne',
    Real.log_exp, Real.log_exp, log_laplaceScale l m hA, log_laplaceScale l m hu,
    Real.log_mul (by linarith : A ≠ 0) (Real.exp_pos _).ne', Real.log_exp]
  constructor <;> linarith

end Rati.SLT
