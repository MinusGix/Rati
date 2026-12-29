/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.QuadraticScore

/-! # A simultaneous local likelihood approximation in mean absolute error

The null score provides one common noise variable for all
likelihood comparisons. No distributional approximation for
that noise is required.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set Rati.Learning

variable {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ} {Z : A → ℝ}
    {J H : ℝ} {v s : unitInterval}

def likelihoodError (H v s : ℝ) :=
  √(H * s ^ 2 * (v + s ^ 2)) + H * s ^ 2 * (v + s)

def quadraticLog (J v s z : ℝ) := s * z + J * s * (v - s / 2)

theorem QuadraticScore.approx (h : QuadraticScore P Z J H) (v : unitInterval) :
    ∃ c : ProbDist.Coupling (P 0) (P v), ∀ s : unitInterval, s.val ≤ 1 / 2 →
      c.law.expect (fun x =>
        |logEvidence P s x.2 - quadraticLog J v.val s.val (Z x.1)|) ≤
      likelihoodError H v.val s.val := by
  obtain ⟨c, hc⟩ := h.coupled v
  refine ⟨c, fun s hs => ?_⟩
  have hm : c.law.expect (scoreError P Z s) = (P v).expect (logEvidence P s) := by
    unfold scoreError
    rw [ProbDist.expect_sub, ProbDist.expect_const_mul, c.left Z, c.right (logEvidence P s),
      h.mean, mul_zero, sub_zero]
  have hh := c.law.expect_abs_error (scoreError P Z s) (a := J * s.val * (v.val - s.val / 2))
    (hc s hs) (hm.symm ▸ h.bias v s hs)
  simpa only [scoreError, quadraticLog, likelihoodError, sub_sub] using hh

theorem likelihoodError_nonneg {H v s : ℝ} (hh : 0 ≤ H) (hv : 0 ≤ v) (hs : 0 ≤ s) :
    0 ≤ likelihoodError H v s := by unfold likelihoodError; positivity

end Rati.SLT.Switch
