/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RelativeEvidence

/-!
# Finite contrasts for relative evidence and posterior moments

The same contrasts that separate alternatives bound a screened
likelihood under the truth. These bounds apply also to a restriction
of the prior, possibly different at each sample size.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning BinaryRegression Contrast DiscountProbe MeasureTheory Filter Set

variable {W J : Type*} [MeasurableSpace W] {n : ℕ}

structure Detection (μ : Measure W) (u : ℕ → ℝ) (v : W → ℕ → ℝ)
    (d : J → Fin n → ℝ) (t : ℝ) (H : W → ℝ) : Prop where
  path : Measurable v
  pos : 0 < t
  strength_le : ∀ j, strength (d j) ≤ t
  detects : Detected μ u v d t H
  measurable : Measurable H
  nonneg : 0 ≤ H
  bounded : ∃ C, ∀ w, H w ≤ C

namespace Detection

variable {μ : Measure W} {u : ℕ → ℝ} {v : W → ℕ → ℝ} {d : J → Fin n → ℝ}
  {t : ℝ} {H : W → ℝ} (h : Detection μ u v d t H)

include h

theorem restrict (S : Set W) : Detection (μ.restrict S) u v d t H :=
  { h with detects := ae_restrict_of_ae h.detects }

variable [IsFiniteMeasure μ]

theorem integrable : Integrable (detectMoment H) μ := by
  obtain ⟨C,hc⟩ := h.bounded
  refine (integrable_const (Real.exp (C/4))).mono' (by
    unfold detectMoment
    have := h.measurable
    fun_prop) (Eventually.of_forall fun w => ?_)
  rw [detectMoment,Real.norm_of_nonneg (Real.exp_pos _).le,Real.exp_le_exp]
  exact div_le_div_of_nonneg_right (hc w) (by norm_num)

theorem square : Integrable (fun w => detectMoment H w ^ 2) μ := by
  obtain ⟨C,hc⟩ := h.bounded
  refine (integrable_const (Real.exp (C/4) ^ 2)).mono' (h.integrable.aestronglyMeasurable.pow 2)
    (Eventually.of_forall fun w => ?_)
  rw [Real.norm_of_nonneg (sq_nonneg _)]
  exact pow_le_pow_left₀ (Real.exp_pos _).le (Real.exp_le_exp.mpr
    (div_le_div_of_nonneg_right (hc w) (by norm_num))) 2

theorem mass_integrable : Integrable (fun w => Real.exp (-H w / 2)) μ := by
  simp only [neg_div]
  have hh := h.measurable
  exact BinaryEvidence.mass_integrable (by fun_prop)
    (fun w => div_nonneg (h.nonneg _) (by norm_num))

theorem mass_restrict (S : Set W) : testMass (μ.restrict S) H ≤ testMass μ H :=
  integral_mono_measure Measure.restrict_le_self
    (Eventually.of_forall fun _ => (Real.exp_pos _).le) h.mass_integrable

variable [Fintype J] [Nonempty J]

omit [Nonempty J] in
theorem screened :
    (truth u n).expect (fun a => evidenceAt μ u v n a *
      test (fun i : Fin n => u i) d t a) ≤ testMass μ H * Real.sqrt 2 := by
  have hu := numerator_bound h.path h.pos h.strength_le h.detects
    (g := fun _ => 1) (by simp) h.mass_integrable
    (Eventually.of_forall fun w => by
      rw [one_pow,one_mul,Real.exp_le_exp]
      linarith only [show 0 ≤ H w from h.nonneg w])
  simp only [one_pow] at hu
  refine le_trans (le_of_eq ?_) hu
  rw [ProbDist.expect]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [← mul_assoc, evidenceAt, mul_div_cancel₀ _ (truth_pos u a).ne']
  rfl

theorem mean_moment :
    (truth u n).expect (fun a => |report μ v (detectMoment H) n a|) * locality μ u v n ≤
      Real.sqrt (2 * Fintype.card J) * testMass μ H :=
  (report_expectation h.path h.integrable h.square u le_rfl).trans
    (moment_bound h.path h.pos h.strength_le h.detects le_rfl h.measurable h.nonneg h.square)

end Detection

end Rati.SLT.BinaryEvidence
