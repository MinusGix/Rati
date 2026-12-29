/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationPanel
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-! # Weak recovery of a population or a feature distribution

The parameter space is compact and the probabilities of finite
records depend continuously on the parameter. No assumptions on
the smoothness or support of the population law are needed.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

variable {W X : Type*} [MetricSpace W] [CompactSpace W] [MeasurableSpace W] [BorelSpace W]
    {M : HistoryModel W} {n N : ℕ → ℕ}

def ContinuousRows (M : HistoryModel W) : Prop :=
  ∀ n a, Continuous fun w => (M.rows n).law w a

theorem ContinuousRows.regular (h : M.ContinuousRows) : Panel.Regular M.panel :=
  fun n => continuous_pi fun a =>
    ProbabilityMeasure.continuous_integral_boundedContinuousFunction
      (BoundedContinuousFunction.mkOfCompact ⟨_, h n a⟩)

variable {D : Type*} [MetricSpace D] {F : ProbabilityMeasure W → D}

/-- For a nonconstant continuous population target, pointwise and
uniform learnability agree, including along irregular schedules. -/
theorem panel_uniform_iff (hc : M.ContinuousRows) (hf : Continuous F)
    {μ ν : ProbabilityMeasure W} (hne : F μ ≠ F ν) :
    (∃ R : Panel.Estimator Row D n N, Panel.Uniform M.panel F R) ↔
      ∃ R : Panel.Estimator Row D n N, Panel.Consistent M.panel F R := by
  let _ : Nonempty (ProbabilityMeasure W) := ⟨μ⟩
  rw [Panel.uniform_iff hc.regular hf (M.panel_persistent hne)]
  refine ⟨fun h => (Panel.learnable_iff hc.regular hf h.2).mpr h.1, ?_⟩
  exact fun ⟨_, h⟩ => ⟨h.along, h.panel_grows (M.panel_persistent hne)⟩

theorem panel_resources (hc : M.ContinuousRows) (hf : Continuous F)
    (ha : Panel.Ambiguous M.panel F) :
    (∃ R : Panel.Estimator Row D n N, Panel.Consistent M.panel F R) ↔
      Panel.Identified M.panel F ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop := by
  obtain ⟨μ, _, hne, _⟩ := ha 0
  let _ : Nonempty (ProbabilityMeasure W) := ⟨μ⟩
  refine ⟨fun ⟨_, h⟩ => ⟨fun x y he => h.along x y fun k _ => he k,
    h.length_grows ha, h.panel_grows (M.panel_persistent hne)⟩, ?_⟩
  exact fun h => (Panel.resources_iff hc.regular hf h.1 (M.panel_persistent hne) ha).mpr h.2

variable [MetricSpace X] [MeasurableSpace X] [BorelSpace X] [TopologicalSpace.SeparableSpace X]
    {f : W → X}

/-- Compare distributions of a feature by the Lévy–Prokhorov metric. -/
def featureLaw (f : W → X) (μ : ProbabilityMeasure W) :
    LevyProkhorov (ProbabilityMeasure X) :=
  LevyProkhorov.probabilityMeasureHomeomorph (μ.map f)

omit [CompactSpace W] in
theorem continuous_featureLaw (hf : Continuous f) : Continuous (featureLaw f) :=
  LevyProkhorov.probabilityMeasureHomeomorph.continuous.comp
    (ProbabilityMeasure.continuous_map hf)

omit [MetricSpace W] [CompactSpace W] [BorelSpace W] in
theorem featureLaw_eq {μ ν : ProbabilityMeasure W} :
    featureLaw f μ = featureLaw f ν ↔
      (μ : Measure W).map f = (ν : Measure W).map f := by
  rw [featureLaw, featureLaw, LevyProkhorov.probabilityMeasureHomeomorph.injective.eq_iff,
    ← ProbabilityMeasure.toMeasure_injective.eq_iff]
  rfl

/-- Infinite feature range forces longer records. Sampling more
agents and increasing the horizon at arbitrary relative rates then
suffice exactly when the feature distribution is identified. -/
theorem feature_resources (hc : M.ContinuousRows) (hf : Continuous f)
    (hi : (range f).Infinite) :
    (∃ R : Panel.Estimator Row (LevyProkhorov (ProbabilityMeasure X)) n N,
      Panel.Consistent M.panel (featureLaw f) R) ↔
      Panel.Identified M.panel (featureLaw f) ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop :=
  panel_resources hc (continuous_featureLaw hf)
    (M.feature_ambiguous hf.measurable hi fun _ _ h =>
      LevyProkhorov.probabilityMeasureHomeomorph.injective h)

/-- If the experiment determines precisely the law of a continuous
label, it identifies a continuous feature law exactly when that feature
is constant on each label fiber. -/
theorem feature_identified_iff {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {g : W → Y} (hg : Continuous g) (hf : Continuous f)
    (h : ∀ μ ν : ProbabilityMeasure W, (∀ k, M.panel.law k μ = M.panel.law k ν) ↔
      (μ : Measure W).map g = (ν : Measure W).map g) :
    Panel.Identified M.panel (featureLaw f) ↔ ∀ x y, g x = g y → f x = f y := by
  constructor
  · intro hI x y he
    let δ (w : W) : ProbabilityMeasure W := ⟨Measure.dirac w, inferInstance⟩
    have hd : (Measure.dirac x).map g = (Measure.dirac y).map g := by
      rw [Measure.map_dirac, Measure.map_dirac, he]
    have hh : (Measure.dirac x).map f = (Measure.dirac y).map f :=
      featureLaw_eq.mp (hI (δ x) (δ y) ((h _ _).mpr hd))
    rw [Measure.map_dirac, Measure.map_dirac] at hh
    by_contra hn
    have heq := congrArg (fun μ : Measure X => μ {f x}) hh
    simp [Ne.symm hn] at heq
  intro hs μ ν he
  apply featureLaw_eq.mpr
  have hz := (h μ ν).mp he
  refine ext_of_generate_finite _ ?_ isPiSystem_isClosed (fun s hc => ?_) (by simp)
  · rw [BorelSpace.measurable_eq (α := X), borel_eq_generateFrom_isClosed]
  change IsClosed s at hc
  have hm := ((hc.preimage hf).isCompact.image hg).measurableSet
  have hs' : g ⁻¹' (g '' (f ⁻¹' s)) = f ⁻¹' s := by
    refine subset_antisymm ?_ (subset_preimage_image _ _)
    rintro y ⟨x, hx, hxy⟩
    exact (show f y ∈ s by rw [← hs _ _ hxy]; exact hx)
  rw [Measure.map_apply hf.measurable hc.measurableSet,
    Measure.map_apply hf.measurable hc.measurableSet, ← hs',
    ← Measure.map_apply hg.measurable hm, ← Measure.map_apply hg.measurable hm, hz]

theorem feature_uniform_iff (hc : M.ContinuousRows) (hf : Continuous f)
    (hi : (range f).Infinite) :
    (∃ R : Panel.Estimator Row (LevyProkhorov (ProbabilityMeasure X)) n N,
      Panel.Uniform M.panel (featureLaw f) R) ↔
      Panel.Identified M.panel (featureLaw f) ∧ Tendsto n atTop atTop ∧ Tendsto N atTop atTop := by
  obtain ⟨_, _, hd, _⟩ := M.feature_ambiguous hf.measurable hi
    (F := featureLaw f) (fun _ _ h => LevyProkhorov.probabilityMeasureHomeomorph.injective h) 0
  rw [panel_uniform_iff hc (continuous_featureLaw hf) hd, feature_resources hc hf hi]

end Rati.SLT.BinaryEvidence.HistoryModel
