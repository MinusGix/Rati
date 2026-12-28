/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.BinaryEvidence
import RatiSLT.BinaryRegression

/-!
# Mixtures of binary regression histories

Draw a parameter once. At each time the independent sign has specified
half log odds. Weighting the prior by a nonnegative integrable function
includes both the evidence and the numerator for posterior cost.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence

open Rati.Learning MeasureTheory SingularLearningTheory Filter DiscountProbe
open scoped Topology

variable {W : Type*} [MeasurableSpace W] {Ω : Type*} [MeasurableSpace Ω]
  {P : Measure Ω} [IsProbabilityMeasure P] {X : ℕ → Ω → Bool}
  {μ : Measure W} {v : W → ℕ → ℝ} {g : W → ℝ}

def model (v : W → ℕ → ℝ) (n : ℕ) (w : W) :=
  BinaryRegression.law (fun i : Fin n => v w i)

def weight (μ : Measure W) (v : W → ℕ → ℝ) (g : W → ℝ) : Weight :=
  fun n a => ∫ w, g w * model v n w a ∂μ

theorem model_measurable (hv : Measurable v) (n : ℕ) (a : Row n) :
    Measurable fun w => model v n w a :=
  (BinaryRegression.continuous_law a).measurable.comp
    (f := fun w (i : Fin n) => v w i)
    (Measurable.of_eval fun i => (measurable_pi_apply i.val).comp hv)

omit [MeasurableSpace W] in
theorem model_snoc (v : W → ℕ → ℝ) (n : ℕ) (w : W) (a : Row n) (b : Bool) :
    model v (n + 1) w (follow a b) = model v n w a * choice (v w n) b := by
  simp only [model, BinaryRegression.law, ProbDist.pi_apply]
  rw [Fin.prod_univ_castSucc]
  simp only [follow, Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last]

omit [MeasurableSpace W] in
theorem model_split (v : W → ℕ → ℝ) (n : ℕ) (w : W) (a : Row n) :
    model v (n + 1) w (follow a true) + model v (n + 1) w (follow a false) = model v n w a := by
  rw [model_snoc, model_snoc, ← mul_add, ← Fintype.sum_bool, ProbDist.sum_eq_one, mul_one]

theorem weighted_integrable (hv : Measurable v) (hg : Integrable g μ) (n : ℕ) (a : Row n) :
    Integrable (fun w => g w * model v n w a) μ := by
  refine hg.mono (hg.aestronglyMeasurable.mul (model_measurable hv n a).aestronglyMeasurable)
    (Eventually.of_forall fun w => ?_)
  rw [norm_mul, Real.norm_of_nonneg ((model _ _ _).nonneg _)]
  exact mul_le_of_le_one_right (norm_nonneg _) ((model _ _ _).le_one _)

theorem weight_coherent (hv : Measurable v) (hg : Integrable g μ) (h₀ : 0 ≤ g) :
    Coherent (weight μ v g) := by
  refine ⟨fun n a => integral_nonneg fun w => mul_nonneg (h₀ w) ((model _ _ _).nonneg _), ?_⟩
  intro n a
  rw [weight, weight, weight, ← integral_add (weighted_integrable hv hg _ _)
    (weighted_integrable hv hg _ _)]
  simp_rw [← mul_add, model_split]

theorem ae_weight_limit (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    (hv : Measurable v) (hg : Integrable g μ) (h₀ : 0 ≤ g) :
    ∀ᵐ ω ∂P, ∃ c ≥ (0 : ℝ),
      Tendsto (fun n => relative (weight μ v g) n (history X n ω)) atTop (𝓝 c) :=
  (weight_coherent hv hg h₀).ae_limit hiid

theorem relative_eq (μ : Measure W) (v : W → ℕ → ℝ) (g : W → ℝ) (n : ℕ) (a : Row n) :
    relative (weight μ v g) n a = ∫ w, 2 ^ n * (g w * model v n w a) ∂μ := by
  rw [integral_const_mul]
  rfl

theorem posterior_eq (μ : Measure W) (v : W → ℕ → ℝ) (g : W → ℝ) (n : ℕ) (a : Row n) :
    posteriorMean μ Set.univ g (fun w => model v n w a) =
      relative (weight μ v g) n a / relative (weight μ v 1) n a := by
  rw [relative, relative, mul_div_mul_left _ _ (by positivity)]
  simp only [weight, Pi.one_apply, one_mul, posteriorMean, setIntegral_univ]

def reference (n : ℕ) := probeChannel (fun _ : Fin n => 0) 0

theorem expect_test (hv : Measurable v) (hg : Integrable g μ) (n : ℕ) (f : Row n → ℝ) :
    (reference n).expect (fun a => relative (weight μ v g) n a * f a) =
    ∫ w, g w * (model v n w).expect f ∂μ := by
  unfold reference
  simp only [ProbDist.expect, Finset.mul_sum, ← mul_assoc]
  rw [integral_finsetSum _ (fun a _ => (weighted_integrable hv hg n a).mul_const (f a))]
  refine Finset.sum_congr rfl fun a _ => ?_
  have he : probeChannel (fun _ : Fin n => 0) 0 a = (2 : ℝ)⁻¹ ^ n := by
    simp [probeChannel_apply, likelihood, choice_zero, ProbDist.uniform_apply]
  rw [integral_mul_const, he, relative, weight, inv_pow]
  field_simp

omit [IsProbabilityMeasure P] in
/-- The change of measure identity holds for any real test of the record. -/
theorem integrate_test (hiid : IsIIDSample (choice 0).toPMF.toMeasure X P)
    (hv : Measurable v) (hg : Integrable g μ) (n : ℕ) (f : Row n → ℝ) :
    (∫ ω, relative (weight μ v g) n (history X n ω) * f (history X n ω) ∂P) =
    ∫ w, g w * (model v n w).expect f ∂μ := by
  unfold history
  rw [(fair_prefix hiid n).integral_joint (fun a => relative (weight μ v g) n a * f a)]
  exact expect_test hv hg n f

end Rati.SLT.BinaryEvidence
