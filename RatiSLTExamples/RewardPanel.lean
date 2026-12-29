/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.WeakPanel
import RatiSLTExamples.PopulationReward

/-! # Learning reward populations from panels of demonstrators

Restrict the parameter to a known compact set K of reward–amplitude
pairs. Both coordinates may vary and the population may have atoms
or arbitrary dependence between coordinates.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open BinaryEvidence.HistoryModel ProbabilityTheory
open scoped ENNReal Topology

variable {K : Set (ℝ × ℝ)} {α : ℝ} {n N : ℕ → ℕ}

def restricted (α : ℝ) (K : Set (ℝ × ℝ)) :=
  (model α).precomp (X := K) Subtype.val measurable_subtype_coe

private theorem continuous_choice (b : Bool) : Continuous fun z => choice z b := by
  simp only [choice, Rati.Irrationality.boltzPolicy_apply, Fintype.sum_bool]
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  intro z
  positivity

theorem continuous_records (α : ℝ) (hy : ∀ w : K, 0 ≤ w.val.2) :
    (restricted α K).ContinuousRows := by
  intro k a
  change Continuous fun w : K => ((powerPlan α).readout (response w.val)).law 1 k a
  simp only [law_apply, likelihood, probes, readout, powerPlan, fixed, mul_one]
  apply continuous_finsetProd
  intro i _
  refine (continuous_choice _).comp ?_
  unfold response curve
  apply Continuous.div₀
  · fun_prop
  · fun_prop
  intro w
  have := hy w
  unfold decay
  positivity

theorem continuous_coefficients : Continuous coefficients := by
  unfold coefficients leading
  fun_prop

variable [CompactSpace K]

theorem compact_response (hy : ∀ w : K, 0 ≤ w.val.2) (μ : ProbabilityMeasure K) :
    BoundedResponse ((μ : Measure K).map Subtype.val) := by
  have he := MeasurableEmbedding.subtype_coe
    (isCompact_iff_compactSpace.mpr (inferInstance : CompactSpace K)).measurableSet
  obtain ⟨B, hb⟩ := isCompact_univ.exists_bound_of_continuousOn
    (continuous_coefficients.comp (continuous_subtype_val (p := fun w => w ∈ K))).continuousOn
  refine ⟨he.ae_map_iff.mpr (.of_forall hy), B, he.ae_map_iff.mpr (.of_forall fun w => ?_)⟩
  simpa only [Function.comp_apply, Prod.norm_def, Real.norm_eq_abs, coefficients, max_le_iff]
    using hb w (mem_univ w)

theorem restricted_laws (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (μ ν : ProbabilityMeasure K) :
    (∀ k, (restricted α K).panel.law k μ = (restricted α K).panel.law k ν) ↔
      (μ : Measure K).map (coefficients ∘ Subtype.val) =
        (ν : Measure K).map (coefficients ∘ Subtype.val) := by
  rw [← Measure.map_map measurable_coefficients measurable_subtype_coe,
    ← Measure.map_map measurable_coefficients measurable_subtype_coe,
    ← population_iff ha (compact_response hy μ) (compact_response hy ν)]
  apply forall_congr'
  intro k
  change ((restricted α K).rows k).population μ = ((restricted α K).rows k).population ν ↔ _
  rw [restricted, precomp_law, precomp_law]
  rfl

variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]
    [TopologicalSpace.SeparableSpace X] {f : K → X}

/-- Only the zero-product class can confound a feature. -/
def RespectsZero (f : K → X) : Prop :=
  ∀ w v : K, leading w.val = 0 → leading v.val = 0 → f w = f v

theorem panel_feature_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2) (hf : Continuous f) :
    Panel.Identified (restricted α K).panel (featureLaw f) ↔ RespectsZero f := by
  rw [feature_identified_iff (continuous_coefficients.comp continuous_subtype_val) hf
    (restricted_laws ha hy)]
  constructor
  · intro h w v hw hv
    exact h w v (by simp [coefficients, hw, hv])
  intro hz w v he
  change coefficients w.val = coefficients v.val at he
  have hp : leading w.val = leading v.val := congrArg Prod.fst he
  by_cases hw : leading w.val = 0
  · exact hz w v hw (hp.symm.trans hw)
  have hv := congrArg representative he
  rw [representative_pair hw, representative_pair (hp ▸ hw)] at hv
  exact congrArg f (Subtype.ext hv)

/-- A sharp criterion for an arbitrary continuous feature with
infinite range, valid for every positive decay power. -/
theorem reward_panel_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hi : (range f).Infinite) :
    (∃ R : Panel.Estimator Row (LevyProkhorov (ProbabilityMeasure X)) n N,
      Panel.Consistent (restricted α K).panel (featureLaw f) R) ↔
      RespectsZero f ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop := by
  rw [feature_resources (continuous_records α hy) hf hi, panel_feature_iff ha hy hf]

theorem reward_panel_uniform_iff (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hi : (range f).Infinite) :
    (∃ R : Panel.Estimator Row (LevyProkhorov (ProbabilityMeasure X)) n N,
      Panel.Uniform (restricted α K).panel (featureLaw f) R) ↔
      RespectsZero f ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop := by
  rw [feature_uniform_iff (continuous_records α hy) hf hi, panel_feature_iff ha hy hf]

theorem feature_uniform [Nonempty K] (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hf : Continuous f) (hz : RespectsZero f)
    (hn : Tendsto n atTop atTop) (hN : Tendsto N atTop atTop) :
    ∃ R : Panel.Estimator Row (LevyProkhorov (ProbabilityMeasure X)) n N,
      Panel.Uniform (restricted α K).panel (featureLaw f) R := by
  let _ : Nonempty (ProbabilityMeasure K) :=
    ⟨⟨Measure.dirac (Classical.arbitrary K), inferInstance⟩⟩
  exact ((panel_feature_iff ha hy hf).mpr hz).uniform (continuous_records α hy).regular
    (continuous_featureLaw hf) hn hN

/-- With strictly positive amplitude, reward is learnable even
if an arbitrary part of the population has exactly zero reward. -/
theorem reward_uniform [Nonempty K] (ha : 0 < α) (hy : ∀ w : K, 0 < w.val.2)
    (hn : Tendsto n atTop atTop) (hN : Tendsto N atTop atTop) :
    ∃ R : Panel.Estimator Row (LevyProkhorov (ProbabilityMeasure ℝ)) n N,
      Panel.Uniform (restricted α K).panel (featureLaw fun w : K => w.val.1) R := by
  refine feature_uniform ha (fun w => (hy w).le) (continuous_fst.comp continuous_subtype_val)
    ?_ hn hN
  intro w v hw hv
  exact ((mul_eq_zero.mp hw).resolve_right (hy w).ne').trans
    ((mul_eq_zero.mp hv).resolve_right (hy v).ne').symm

/-- Off the axes the entire joint law can be learned. -/
theorem pair_uniform [Nonempty K] (ha : 0 < α) (hy : ∀ w : K, 0 ≤ w.val.2)
    (hp : ∀ w : K, leading w.val ≠ 0) (hn : Tendsto n atTop atTop)
    (hN : Tendsto N atTop atTop) :
    ∃ R : Panel.Estimator Row (LevyProkhorov (ProbabilityMeasure (ℝ × ℝ))) n N,
      Panel.Uniform (restricted α K).panel (featureLaw Subtype.val) R :=
  feature_uniform ha hy continuous_subtype_val (fun w _ hw _ => (hp w hw).elim) hn hN

end Rati.SLT.DiscountProbe.Saturating
