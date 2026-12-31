/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Thermal
import Mathlib.MeasureTheory.Measure.Prokhorov
import Mathlib.MeasureTheory.Measure.LevyProkhorovMetric

/-!
# Weak laws of random measures

A random posterior takes values in the space of probability measures
with its weak topology. We reconcile the Giry σ-algebra and the Borel
σ-algebra and supply a quantitative way to pass from signed tests to
the Lévy–Prokhorov distance. The measurability argument uses compact
approximations to a probability, without requiring the space of laws
itself to be locally compact.
-/

noncomputable section
namespace Rati.SLT.Phase.WeakLaws

open MeasureTheory ProbabilityTheory Filter Topology Real Set Function

open TopologicalSpace Metric
open scoped ENNReal NNReal

section Topology

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]

/-- The Giry σ-algebra is contained in the weak Borel σ-algebra. -/
theorem giry_le : (inferInstance : MeasurableSpace (ProbabilityMeasure E)) ≤
    borel (ProbabilityMeasure E) := by
  let : MeasurableSpace (ProbabilityMeasure E) := borel _
  let : BorelSpace (ProbabilityMeasure E) := ⟨rfl⟩
  suffices Measurable (fun μ : ProbabilityMeasure E => (μ : Measure E)) from this.comap_le
  refine Measure.measurable_of_measurable_coe _ ?_
  refine MeasurableSpace.induction_on_inter (C := fun s _ =>
    Measurable fun μ : ProbabilityMeasure E => (μ : Measure E) s)
    BorelSpace.measurable_eq isPiSystem_isOpen ?_ ?_ ?_ ?_
  · simp
  · intro s hs
    exact LowerSemicontinuous.measurable (lowerSemicontinuous_iff_le_liminf.mpr
      fun μ => ProbabilityMeasure.le_liminf_measure_open_of_tendsto tendsto_id hs)
  · intro s hs hm
    simp only [measure_compl hs (measure_ne_top _ _), measure_univ]
    exact measurable_const.sub hm
  · intro s hd hs hm
    simp only [measure_iUnion hd hs]
    exact Measurable.tsum hm

/-- The compactly supported probabilities form a separable dense
subspace, using a countable exhaustion of the base. -/
theorem secondCountable (E : Type*) [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [SigmaCompactSpace E] :
    SecondCountableTopology (ProbabilityMeasure E) := by
  classical
  suffices SeparableSpace (ProbabilityMeasure E) by
    let := metrizableSpaceMetric (ProbabilityMeasure E)
    infer_instance
  apply isSeparable_univ_iff.mp
  let K := compactCovering E
  have hc : ∀ n, IsCompact (K n) := isCompact_compactCovering E
  let push (n : ℕ) (μ : ProbabilityMeasure (K n)) := μ.map (Subtype.val : K n → E)
  have hs (n : ℕ) : IsSeparable (range (push n)) := by
    let := isCompact_iff_compactSpace.mp (hc n)
    exact (isCompact_range (ProbabilityMeasure.continuous_map
      (continuous_subtype_val (p := fun x => x ∈ K n)))).isSeparable
  refine (IsSeparable.iUnion hs).closure.mono ?_
  intro μ _
  obtain ⟨a,-⟩ := nonempty_of_measure_ne_zero
    (show (μ : Measure E) (univ : Set E) ≠ 0 by simp)
  let f (n : ℕ) (x : E) := if x ∈ K n then x else a
  have hm (n) : Measurable (f n) := Measurable.ite (hc n).measurableSet
    measurable_id measurable_const
  have ht : Tendsto (fun n => μ.map (f n)) atTop (𝓝 μ) := by
    refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => ?_
    simp only [ProbabilityMeasure.toMeasure_map, integral_map
      (hm _).aemeasurable g.continuous.aestronglyMeasurable]
    refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖)
      (fun n => (g.continuous.measurable.comp (hm n)).aestronglyMeasurable)
      (integrable_const _) (fun _ => .of_forall fun _ => g.norm_coe_le_norm _)
      (.of_forall fun x => ?_)
    obtain ⟨m, hm⟩ := exists_mem_compactCovering x
    apply tendsto_const_nhds.congr'
    filter_upwards [eventually_ge_atTop m] with n hn
    exact congrArg g (ite_eq_left (show x ∈ K n from compactCovering_subset E hn hm)).symm
  refine mem_closure_of_tendsto ht ?_
  obtain ⟨m, hm'⟩ := exists_mem_compactCovering a
  filter_upwards [eventually_ge_atTop m] with n hn
  have hf (x) : f n x ∈ K n := by
    unfold f
    split
    · assumption
    · exact compactCovering_subset E hn hm'
  refine mem_iUnion.mpr ⟨n, μ.map (fun x => (⟨f n x, hf x⟩ : K n)), ?_⟩
  apply Subtype.ext
  exact Measure.map_map measurable_subtype_coe (hm n).subtype_mk

private def tests (μ : ProbabilityMeasure E) (f : BoundedContinuousFunction E ℝ≥0) :=
  ∫⁻ x, (f x : ℝ≥0∞) ∂(μ : Measure E)

private theorem inducing_tests : IsInducing (tests (E := E)) := by
  refine isInducing_iff_nhds.mpr fun μ => le_antisymm ?_ ?_
  · exact tendsto_iff_comap.mp (tendsto_pi_nhds.mpr fun f =>
      (ProbabilityMeasure.continuous_lintegral_boundedContinuousFunction f).tendsto μ)
  · exact (ProbabilityMeasure.tendsto_iff_forall_lintegral_tendsto
      (μs := id)).mpr (tendsto_pi_nhds.mp tendsto_comap)

/-- On a second countable space of laws, even an uncountable family
of tests generates the weak Borel sets as a σ-algebra. -/
theorem borel_le [SecondCountableTopology (ProbabilityMeasure E)] :
    borel (ProbabilityMeasure E) ≤ (inferInstance : MeasurableSpace (ProbabilityMeasure E)) := by
  have h := (inducing_tests (E := E)).eq_induced
  rw [pi_eq_generateFrom, induced_generateFrom_eq] at h
  rw [borel_eq_generateFrom_of_subbasis h]
  refine MeasurableSpace.generateFrom_le ?_
  rintro _ ⟨_, ⟨s, i, hs, rfl⟩, rfl⟩
  have hm : Measurable (tests (E := E)) := Measurable.of_eval fun f =>
    (Measure.measurable_lintegral (f.continuous.measurable.coe_nnreal_ennreal)).comp
      measurable_subtype_coe
  exact hm (MeasurableSet.pi i.countable_toSet fun f hf => (hs f hf).measurableSet)

/-- Use as a local instance when passing to laws of random measures. -/
theorem borelSpace (E : Type*) [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [SigmaCompactSpace E] : BorelSpace (ProbabilityMeasure E) := by
  let := secondCountable E
  exact ⟨le_antisymm giry_le borel_le⟩

end Topology

section Distance

variable {E : Type*} [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ ν : Measure E} [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
  {r : ℝ}

/-- The ramp supported on the thickening of a measurable set
passes from the unit Lipschitz ball to setwise comparisons. -/
private theorem thickening_bound (hr : 0 < r) (hu : r ≤ 1)
    (h : ∀ g : C(E, ℝ), (∀ x, |g x| ≤ 1) → LipschitzWith 1 g →
      (∫ x, g x ∂μ) - (∫ x, g x ∂ν) ≤ r^2) {s : Set E} (hs : MeasurableSet s)
    {ε : ℝ≥0∞} (he : ENNReal.ofReal r < ε) (hf : ε < ∞) :
    μ s ≤ ν (thickening ε.toReal s) + ε := by
  rcases s.eq_empty_or_nonempty with h' | h'
  · simp [h']
  have hε : r < ε.toReal := (ENNReal.ofReal_lt_iff_lt_toReal hr.le hf.ne).mp he
  let f (x : E) := max 0 (r - infDist x s)
  have hl : LipschitzWith 1 f := by
    simpa using (LipschitzWith.const (0 : ℝ)).max
      ((LipschitzWith.const r).sub (lipschitz_infDist_pt s))
  have hp (x : E) : 0 ≤ f x := le_max_left _ _
  have hb (x : E) : |f x| ≤ r := by
    rw [abs_of_nonneg (hp x)]
    exact max_le hr.le (sub_le_self _ infDist_nonneg)
  have hi (P : Measure E) [IsProbabilityMeasure P] : Integrable f P :=
    (integrable_const r).mono' hl.continuous.aestronglyMeasurable
      (.of_forall fun x => (norm_eq_abs _).le.trans (hb x))
  have hlo : μ.real s * r ≤ ∫ x, f x ∂μ := by
    rw [← smul_eq_mul, ← integral_indicator_const _ hs]
    refine integral_mono ((integrable_const _).indicator hs) (hi μ) fun x => ?_
    by_cases hx : x ∈ s
    · simp only [indicator_of_mem hx, f, infDist_zero_of_mem hx, sub_zero, le_max_right]
    · rw [indicator_of_notMem hx]
      exact hp x
  have hhi : (∫ x, f x ∂ν) ≤ ν.real (thickening ε.toReal s) * r := by
    rw [← smul_eq_mul, ← integral_indicator_const _ isOpen_thickening.measurableSet]
    refine integral_mono (hi ν) ((integrable_const _).indicator
      isOpen_thickening.measurableSet) fun x => ?_
    by_cases hx : x ∈ thickening ε.toReal s
    · rw [indicator_of_mem hx]
      exact (le_abs_self _).trans (hb x)
    rw [indicator_of_notMem hx]
    exact max_le le_rfl (sub_nonpos.mpr (hε.le.trans
      (not_lt.mp (mt (mem_thickening_iff_infDist_lt h').mpr hx))))
  have ht : (∫ x, f x ∂μ) - (∫ x, f x ∂ν) ≤ r^2 :=
    h ⟨f, hl.continuous⟩ (fun x => (hb x).trans hu) hl
  rw [← ENNReal.toReal_le_toReal (measure_ne_top _ _)
    (ENNReal.add_ne_top.mpr ⟨measure_ne_top _ _, hf.ne⟩),
    ENNReal.toReal_add (measure_ne_top _ _) hf.ne]
  change μ.real s ≤ ν.real (thickening ε.toReal s) + ε.toReal
  refine le_trans ?_ (add_le_add le_rfl hε.le)
  apply le_of_mul_le_mul_right _ hr
  linarith

/-- A simultaneous error of at most r² for signed unit Lipschitz
tests bounded by one implies a Lévy–Prokhorov error at most r. -/
theorem prokhorov_le (hr : 0 < r) (hu : r ≤ 1)
    (h : ∀ g : C(E, ℝ), (∀ x, |g x| ≤ 1) → LipschitzWith 1 g →
      |(∫ x, g x ∂μ) - (∫ x, g x ∂ν)| ≤ r^2) :
    levyProkhorovDist μ ν ≤ r := by
  refine ENNReal.toReal_le_of_le_ofReal hr.le
    (levyProkhorovEDist_le_of_forall _ _ _ fun ε s he hf hs => ?_)
  exact ⟨thickening_bound hr hu (fun g hb hl => (abs_le.mp (h g hb hl)).2) hs he hf,
    thickening_bound hr hu (fun g hb hl => by
      rw [← neg_sub]
      exact neg_le.mp (abs_le.mp (h g hb hl)).1) hs he hf⟩

end Distance

/-- Use the Lévy–Prokhorov metric with the original weak topology,
so that distance estimates work on the same type as distributional
convergence. -/
@[instance_reducible] def weakMetric (E : Type*) [MetricSpace E] [SeparableSpace E]
    [MeasurableSpace E] [BorelSpace E] : MetricSpace (ProbabilityMeasure E) :=
  IsEmbedding.comapMetricSpace _ LevyProkhorov.probabilityMeasureHomeomorph.isEmbedding

section Slutsky

variable {Ω Y E : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
  [MetricSpace E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Y} [IsProbabilityMeasure Q]
  {X Z : ℕ → Ω → E} {V : Y → E}

private theorem integral_error (hx : ∀ n, AEMeasurable (X n) P)
    (hz : ∀ n, AEMeasurable (Z n) P)
    (hd : Tendsto (fun x : ℕ × Ω => dist (X x.1 x.2) (Z x.1 x.2))
      (inProbability P) (𝓝 0))
    (g : BoundedContinuousFunction E ℝ) {L : ℝ≥0} (hl : LipschitzWith L g) :
    Tendsto (fun n => (∫ ω, g (X n ω) ∂P) - (∫ ω, g (Z n ω) ∂P)) atTop (𝓝 0) := by
  have hi {U : Ω → E} (h : AEMeasurable U P) : Integrable (fun ω => g (U ω)) P :=
    (integrable_const ‖g‖).mono' (g.continuous.measurable.comp_aemeasurable h).aestronglyMeasurable
      (.of_forall fun _ => g.norm_coe_le_norm _)
  simp_rw [← integral_sub (hi (hx _)) (hi (hz _))]
  refine tendsto_of_subseq_tendsto fun ns hn => ?_
  obtain ⟨ms, -, hm⟩ := ((tendsto_inProbability_iff.mp hd).comp hn).exists_seq_tendsto_ae
  refine ⟨ms, ?_⟩
  rw [← integral_zero Ω ℝ (μ := P)]
  refine tendsto_integral_of_dominated_convergence (fun _ => ‖g‖ + ‖g‖)
    (fun _ => ((hi (hx _)).sub (hi (hz _))).aestronglyMeasurable)
    (integrable_const _) (fun n => .of_forall fun ω => (norm_sub_le _ _).trans
      (add_le_add (g.norm_coe_le_norm _) (g.norm_coe_le_norm _))) ?_
  filter_upwards [hm] with ω hw
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have hw' := hw.const_mul (L:ℝ)
  rw [mul_zero] at hw'
  exact squeeze_zero (fun _ => norm_nonneg _) (fun n => by
    rw [← dist_eq_norm]
    exact hl.dist_le_mul _ _) hw'

/-- Metric Slutsky lemma, including for random probabilities. Only
the distance must tend to zero in outer probability. -/
theorem close_law (h : TendstoInDistribution X atTop V (fun _ => P) Q)
    (hz : ∀ n, AEMeasurable (Z n) P)
    (hd : Tendsto (fun x : ℕ × Ω => dist (X x.1 x.2) (Z x.1 x.2))
      (inProbability P) (𝓝 0)) :
    TendstoInDistribution Z atTop V (fun _ => P) Q := by
  refine ⟨hz, h.aemeasurable_limit, tendsto_iff_forall_lipschitz_integral_tendsto.mpr ?_⟩
  rintro f hf ⟨L, hl⟩
  let g : BoundedContinuousFunction E ℝ := ⟨⟨f, hl.continuous⟩, hf⟩
  have ht := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    h.forall_aemeasurable h.aemeasurable_limit).mp h g
  have he := ht.sub (integral_error h.forall_aemeasurable hz hd g hl)
  simp only [sub_zero, sub_sub_cancel] at he
  simp only [ProbabilityMeasure.coe_mk, integral_map (hz _) hl.continuous.aestronglyMeasurable,
    integral_map h.aemeasurable_limit hl.continuous.aestronglyMeasurable]
  exact he

end Slutsky

end Rati.SLT.Phase.WeakLaws
