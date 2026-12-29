/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConfidenceScale
import RatiSLT.RescaledVolumes
import RatiSLT.Uniform

/-! # A sharp volume law for testing with a vanishing miss probability

For any finite measure of alternatives with power-log volume,
the smallest integrated acceptance at miss tolerance exp(-U)
has order equal to its volume at radius 1/R. The upper bound
uses one deterministic test for all such measures.
-/

noncomputable section
namespace Rati.SLT.LawFamily
open Rati.Learning Rati.Math MeasureTheory Set Filter Experiments
open scoped ENNReal Topology
open Real (exp exp_pos exp_neg exp_sub exp_add exp_le_exp)
open SampleConversion.Rare

variable {W : Type*} [MeasurableSpace W] {x : W} {K : W → ℝ}
    {Y : ℕ → Type*} [∀ n, Fintype (Y n)] {P : ∀ n, LawFamily W (Y n)}
    {U R : ℕ → ℝ}
open SingularLearningTheory
variable {μ : Measure W} [IsFiniteMeasure μ] {l m : ℝ}

theorem ConfidenceScale.use_lower (h : ConfidenceScale P x K U R)
    (hv : HasLLCExponentsOn μ univ K l m) :
    ∃ b > (0 : ℝ), ∀ᶠ n in atTop, ∀ d : Y n → ProbDist Bool ℝ,
      1 - (P n).uptake d x ≤ exp (-U n) →
      b * laplaceScale l m (R n) ≤ ∫ w, (P n).uptake d w ∂μ := by
  obtain ⟨c, hc, hu⟩ := h.necessary
  obtain ⟨b, hb, he⟩ := rescaled_volume_lower hv hc
  refine ⟨b / 2, by positivity, ?_⟩
  filter_upwards [hu, h.precision.eventually he] with n hn hh d hd
  have hi : Integrable ((P n).uptake d) μ :=
    (P n).integrable_law_expect _ (fun y => d y true)
  have hl := setIntegral_mono_on (integrable_const _) hi.integrableOn
    (measurableSet_le h.measurable measurable_const) (hn d hd)
  rw [setIntegral_const, smul_eq_mul] at hl
  refine le_trans ?_ (hl.trans (integral_mono_measure Measure.restrict_le_self
    (.of_forall fun w => ((P n).uptake_mem d w).1) hi))
  linarith only [hh]

theorem ConfidenceScale.use_upper (h : ConfidenceScale P x K U R) :
    ∃ d : ∀ n, Y n → Bool,
      (∀ᶠ n in atTop,
        1 - (P n).uptake (fun y => ProbDist.dirac (d n y)) x ≤ exp (-U n)) ∧
      ∀ (ν : Measure W) [IsFiniteMeasure ν] (s t : ℝ), HasLLCExponentsOn ν univ K s t →
        ∃ b > (0 : ℝ), ∀ᶠ n in atTop,
          (∫ w, (P n).uptake (fun y => ProbDist.dirac (d n y)) w ∂ν) ≤
            b * laplaceScale s t (R n) := by
  obtain ⟨d, M, hM, hd⟩ := h.attainable
  refine ⟨d, hd.mono fun _ hh => hh.1, ?_⟩
  intro ν _ s t hv
  obtain ⟨_, _, b, hb, hu⟩ := uniform_laplace_bounds hv MeasurableSet.univ
    (measure_ne_top _ _) h.measurable (fun w _ => h.nonneg w)
  refine ⟨M * b, by positivity, ?_⟩
  filter_upwards [hd, h.precision.eventually (eventually_ge_atTop 2)] with n hn hr
  rw [mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hu (R n) hr).2 hM.le)
  rw [laplaceIntegral, setIntegral_univ, ← integral_const_mul]
  have hi : Integrable (fun w => exp (-(R n * K w))) ν := by
    have hm := h.measurable
    refine (integrable_const (1 : ℝ)).mono' (by fun_prop) ?_
    exact .of_forall fun w => by
      rw [Real.norm_of_nonneg (exp_pos _).le, Real.exp_le_one_iff]
      exact neg_nonpos.mpr (mul_nonneg (by linarith) (h.nonneg w))
  exact integral_mono ((P n).integrable_law_expect _ (fun y => ProbDist.dirac (d n y) true))
    (hi.const_mul _) hn.2

end Rati.SLT.LawFamily
