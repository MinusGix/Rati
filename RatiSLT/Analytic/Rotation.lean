/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Field
import RatiSLT.Phase.Visibility
import Mathlib.MeasureTheory.Topology
import Mathlib.MeasureTheory.Measure.Support
import Mathlib.MeasureTheory.Measure.Hausdorff
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Probability.Distributions.Gaussian.Fernique
/-!
# Density of the limiting response

A CLT in the space of continuous functions need not have full support.
We only use finite-dimensional Gaussianity and centering. Rotating two
independent copies gives another copy, and on every such arc a real
analytic observable either stays constant or has a density with respect
to the angle. This yields a dichotomy for the law of the observable,
even when the Gaussian field is degenerate or has infinite rank.

The converse null-set statement on intervals between support values
is useful for deciding which sides of a limiting threshold have
positive probability.
-/

noncomputable section
namespace Rati.SLT.Phase.Rotation

open Filter Topology MeasureTheory ProbabilityTheory Real Set SingularLearningTheory

private theorem null_image {s : Set ℝ} (hs : volume s = 0)
    {f : ℝ → ℝ} {K : NNReal} (hf : LipschitzOnWith K f s) : volume (f '' s) = 0 := by
  have h := hf.hausdorffMeasure_image_le (d := 1) zero_le_one
  rwa [hausdorffMeasure_real, hs, mul_zero, nonpos_iff_eq_zero] at h

private theorem regular {f : ℝ → ℝ} {s : Set ℝ} (hs : volume s = 0)
    {x : ℝ} (h : HasStrictDerivAt f (deriv f x) x) (hne : deriv f x ≠ 0) :
    x ∉ ((volume : Measure ℝ).restrict (f ⁻¹' s)).support := by
  let g := h.localInverse f _ _ hne
  obtain ⟨K, T, ht, hk⟩ :=
    (h.to_localInverse hne).hasStrictFDerivAt.exists_lipschitzOnWith
  have hu : ∀ᶠ y in 𝓝 x, f y ∈ T ∧ g (f y) = y :=
    (h.hasDerivAt.continuousAt.eventually ht).and (h.eventually_left_inverse hne)
  obtain ⟨U, hu, ho, hx⟩ := mem_nhds_iff.mp hu
  refine Measure.notMem_support_iff_exists.mpr ⟨U, ho.mem_nhds hx, ?_⟩
  rw [Measure.restrict_apply ho.measurableSet]
  have hz : volume (T ∩ s) = 0 := measure_mono_null inter_subset_right hs
  refine measure_mono_null ?_ (null_image hz (hk.mono inter_subset_left))
  exact fun y hy => ⟨f y, ⟨(hu hy.1).1, hy.2⟩, (hu hy.1).2⟩

/-- A nonconstant real analytic function pulls null sets back to null sets. -/
theorem arc_null {f : ℝ → ℝ} (hf : AnalyticOnNhd ℝ f univ)
    (hn : ¬ ∀ x, f x = f 0) {s : Set ℝ} (hm : MeasurableSet s) (hs : volume s = 0) :
    volume (f ⁻¹' s) = 0 := by
  have hd : Differentiable ℝ f := fun x => (hf x trivial).differentiableAt
  have he : ∀ᵐ x ∂volume, deriv f x ≠ 0 := by
    rcases hf.deriv.eqOn_zero_or_eventually_ne_zero_of_preconnected
      isPreconnected_univ with h|h
    · exact (hn fun x => is_const_of_deriv_eq_zero hd (fun y => h (mem_univ y)) x 0).elim
    simpa [eventually_iff] using (ae_restrict_le_codiscreteWithin (μ := (volume : Measure ℝ))
      MeasurableSet.univ h)
  have hu := ae_restrict_iff' (hm.preimage hd.continuous.measurable) |>.mp
    (Measure.support_mem_ae (μ := volume.restrict (f ⁻¹' s)))
  suffices ∀ᵐ x ∂volume, x ∉ f ⁻¹' s by simpa [ae_iff, Set.preimage] using this
  filter_upwards [he, hu] with x hx hy
  exact fun h => regular hs (hf x trivial).hasStrictDerivAt hx (hy h)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def arc (x y : E) (t : ℝ) : E := cos t • x + sin t • y

@[simp] theorem start (x y : E) : arc x y 0 = x := by simp [arc]

@[simp] theorem finish (x y : E) : arc x y (π/2) = y := by simp [arc]

def Invariant [MeasurableSpace E] (μ : Measure E) : Prop :=
  ∀ t : ℝ, (μ.prod μ).map (fun p => arc p.1 p.2 t) = μ

def AlongArcs (g : E → ℝ) : Prop :=
  ∀ x y, AnalyticOnNhd ℝ (fun t => g (arc x y t)) univ

theorem continuous_arc :
    Continuous (fun z : (E × E) × ℝ => arc z.1.1 z.1.2 z.2) := by
  unfold arc
  fun_prop

theorem continuous_pair (t : ℝ) : Continuous (fun p : E × E => arc p.1 p.2 t) := by
  unfold arc
  fun_prop

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ] {g : E → ℝ}

/-- An atom or any nonzero singular component forces the entire law
to be constant. The argument does not assume invertible covariance. -/
theorem Invariant.constant_ae (h : Invariant μ) (hg : Measurable g)
    (ha : ∀ᵐ z ∂μ.prod μ, AnalyticOnNhd ℝ (fun t => g (arc z.1 z.2 t)) univ)
    {s : Set ℝ} (hm : MeasurableSet s) (hs : volume s = 0)
    (hp : μ (g ⁻¹' s) ≠ 0) : ∃ a, ∀ᵐ x ∂μ, g x = a := by
  let p (z : E × E) (t : ℝ) :=
    g (arc z.1 z.2 t) ∈ s → g z.1 ∈ s ∧ g z.2 = g z.1
  have hu : MeasurableSet {z : (E × E) × ℝ | p z.1 z.2} := by
    simp only [p, imp_iff_not_or]
    exact ((hm.preimage (hg.comp continuous_arc.measurable)).compl).union
      ((hm.preimage (hg.comp (measurable_fst.fst))).inter
        (measurableSet_eq_fun (hg.comp measurable_fst.snd) (hg.comp measurable_fst.fst)))
  have hv : ∀ᵐ z ∂μ.prod μ, ∀ᵐ t ∂volume, p z t := by
    filter_upwards [ha] with z hz
    by_cases he : ∀ t, g (arc z.1 z.2 t) = g (arc z.1 z.2 0)
    · simp only [start] at he
      exact ae_of_all _ fun t ht => ⟨he t ▸ ht, by simpa using he (π/2)⟩
    have he' : ∀ᵐ t ∂volume, g (arc z.1 z.2 t) ∉ s := by
      simpa [ae_iff, Set.preimage] using arc_null hz he hm hs
    exact he'.mono fun _ hx h' => (hx h').elim
  obtain ⟨t, ht⟩ := ((Measure.ae_ae_comm (p := p) hu).mp hv).exists
  let A : Set (E × E) := {z | g (arc z.1 z.2 t) ∈ s}
  let B : Set (E × E) := {z | g z.1 ∈ s}
  have he : A =ᵐ[μ.prod μ] B := by
    refine ae_eq_of_ae_subset_of_measure_ge (ht.mono fun _ hz hz' => (hz hz').1)
      ?_ (hm.preimage (hg.comp (continuous_pair t).measurable)).nullMeasurableSet
        (measure_ne_top _ _)
    change (μ.prod μ) (Prod.fst ⁻¹' (g ⁻¹' s)) ≤
      (μ.prod μ) ((fun z => arc z.1 z.2 t) ⁻¹' (g ⁻¹' s))
    rw [← Measure.map_apply measurable_fst (hm.preimage hg), Measure.map_fst_prod,
      ← Measure.map_apply (continuous_pair t).measurable (hm.preimage hg), h t]
    simp
  have hx : ∀ᵐ z ∂μ.prod μ, g z.1 ∈ s → g z.2 = g z.1 := by
    filter_upwards [ht, he] with z hz he
    exact fun hz' => (hz (show z ∈ A by rw [he]; exact hz')).2
  obtain ⟨x, hxs, hx⟩ := ((frequently_ae_mem_iff.mpr hp).and_eventually
    (Measure.ae_ae_of_ae_prod hx)).exists
  exact ⟨g x, hx.mono fun _ hy => hy hxs⟩

theorem Invariant.constant (h : Invariant μ) (hg : Measurable g) (ha : AlongArcs g)
    {s : Set ℝ} (hm : MeasurableSet s) (hs : volume s = 0)
    (hp : μ (g ⁻¹' s) ≠ 0) : ∃ a, ∀ᵐ x ∂μ, g x = a :=
  h.constant_ae hg (.of_forall fun z => ha z.1 z.2) hm hs hp

/-- Fields may only be regular on a conull subspace. Analyticity of
the statistic there suffices for the same density conclusion. -/
theorem Invariant.density_ae (h : Invariant μ) (hg : Measurable g)
    (ha : ∀ᵐ z ∂μ.prod μ, AnalyticOnNhd ℝ (fun t => g (arc z.1 z.2 t)) univ)
    (hn : ¬ ∃ a, ∀ᵐ x ∂μ, g x = a) : μ.map g ≪ volume := by
  refine Measure.AbsolutelyContinuous.mk fun s hm hs => ?_
  rw [Measure.map_apply hg hm]
  by_contra hn'
  exact hn (h.constant_ae hg ha hm hs hn')

theorem Invariant.density (h : Invariant μ) (hg : Measurable g) (ha : AlongArcs g)
    (hn : ¬ ∃ a, ∀ᵐ x ∂μ, g x = a) : μ.map g ≪ volume :=
  h.density_ae hg (.of_forall fun z => ha z.1 z.2) hn

/-- Between any two separated levels reached with positive probability
the density is positive almost everywhere. -/
theorem Invariant.interval (h : Invariant μ) (hg : Measurable g) (ha : AlongArcs g)
    {a b : ℝ} (hl : μ {x | g x ≤ a} ≠ 0) (hr : μ {y | b ≤ g y} ≠ 0) :
    volume.restrict (Icc a b) ≪ μ.map g := by
  refine Measure.AbsolutelyContinuous.mk fun s hm hs => ?_
  rw [Measure.map_apply hg hm] at hs
  let p (z : E × E) (t : ℝ) := g (arc z.1 z.2 t) ∉ s
  have hu : MeasurableSet {z : (E × E) × ℝ | p z.1 z.2} :=
    (hm.preimage (hg.comp continuous_arc.measurable)).compl
  have hv : ∀ᵐ z ∂μ.prod μ, ∀ᵐ t ∂volume, p z t := by
    apply (Measure.ae_ae_comm (p := p) hu).mpr
    refine ae_of_all _ fun t => ?_
    have ht := hs
    rw [← h t, Measure.map_apply (continuous_pair t).measurable (hm.preimage hg)] at ht
    simpa [ae_iff, p, Set.preimage] using ht
  have hp : (μ.prod μ) ({x | g x ≤ a} ×ˢ {y | b ≤ g y}) ≠ 0 := by
    rw [Measure.prod_prod]
    exact mul_ne_zero hl hr
  obtain ⟨⟨x, y⟩, ⟨hx, hy⟩, hz⟩ := ((frequently_ae_mem_iff.mpr hp).and_eventually hv).exists
  let f (t : ℝ) := g (arc x y t)
  have hd : Differentiable ℝ f := fun t => (ha x y t trivial).differentiableAt
  have he : volume (f ⁻¹' s) = 0 := by simpa [ae_iff, p, Set.preimage, f] using hz
  have hi := intermediate_value_Icc (show (0:ℝ) ≤ π/2 by positivity) hd.continuous.continuousOn
  rw [Measure.restrict_apply hm]
  refine measure_mono_null ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero _ hd.differentiableOn he)
  rintro w ⟨hw, h₁, h₂⟩
  obtain ⟨t, _, ht⟩ := hi (show w ∈ Icc (f 0) (f (π/2)) from by
    simp only [f, start, finish]
    exact ⟨le_trans hx h₁, le_trans h₂ hy⟩)
  exact ⟨t, show f t ∈ s by rw [ht]; exact hw, ht⟩

/-- The support is closed under circular interpolation. Taking equal
endpoints already yields closure under a range of scalar multiples. -/
theorem Invariant.arc_mem (h : Invariant μ) {x y : E}
    (hx : x ∈ μ.support) (hy : y ∈ μ.support) (t : ℝ) : arc x y t ∈ μ.support := by
  rw [Measure.support_eq_forall_isOpen]
  intro s hs ho
  have hn := (continuous_pair t).continuousAt (x := (x, y)) (ho.mem_nhds hs)
  rw [nhds_prod_eq] at hn
  obtain ⟨u, hu, v, hv, hs'⟩ := mem_prod_iff.mp hn
  rw [← h t, Measure.map_apply (continuous_pair t).measurable ho.measurableSet]
  refine lt_of_lt_of_le ?_ (measure_mono hs')
  rw [Measure.prod_prod]
  exact ENNReal.mul_pos ((Measure.mem_support_iff_forall x).mp hx u hu).ne'
    ((Measure.mem_support_iff_forall y).mp hy v hv).ne'

private theorem gaussian [CompleteSpace E] [IsGaussian μ]
    (hm : ∫ x, id x ∂μ = 0) : Invariant μ := by
  intro t
  have he := congrArg (Measure.map Prod.fst) (IsGaussian.map_rotation_eq_self hm t)
  rw [Measure.map_map measurable_fst (ContinuousLinearMap.rotation t).continuous.measurable,
    Measure.map_fst_prod, measure_univ, one_smul] at he
  exact he

section Field
open ContinuousMap
variable {U X Ω Ω' : Type*} [MetricSpace U] [CompactSpace U]
  [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {q : Measure X} {P : Measure Ω} {Q : Measure Ω'} [IsProbabilityMeasure P]
  [IsProbabilityMeasure Q] {Xs : ℕ → Ω → X} {f : X → U → ℝ}

/-- Centered Gaussian finite-dimensional distributions suffice, without
a representation of the field by any particular basis. -/
theorem field (L : EmpiricalProcessLimit q f Xs P Q) :
    Invariant (Q.map L.Ψlim) := by
  let μ := Q.map L.Ψlim
  have hμ : IsProbabilityMeasure μ :=
    (Measure.isProbabilityMeasure_map_iff L.tendsto.aemeasurable_limit).mpr inferInstance
  change Invariant μ
  intro t
  have hp : IsProbabilityMeasure ((μ.prod μ).map fun p => arc p.1 p.2 t) :=
    (Measure.isProbabilityMeasure_map_iff (continuous_pair t).measurable.aemeasurable).mpr
      inferInstance
  apply Measure.ext_of_fdd
  intro n u
  let ν := μ.map (finiteEval u)
  have hh : ν = Q.map (fun ω j => L.Ψlim ω (u j)) :=
    AEMeasurable.map_map_of_aemeasurable (measurable_finiteEval u).aemeasurable
      L.tendsto.aemeasurable_limit
  have hn : IsGaussian ν := by rw [hh]; exact L.gaussian n u
  have hm : ∫ z, id z ∂ν = 0 := by
    funext i
    rw [eval_integral (integrable_pi_iff.mp IsGaussian.integrable_id), hh]
    exact (integral_map ((measurable_finiteEval u).comp_aemeasurable L.tendsto.aemeasurable_limit)
      (measurable_pi_apply i |>.aestronglyMeasurable)).trans (L.mean_zero (u i))
  have he := gaussian hm t
  unfold ν at he
  rw [Measure.map_prod_map μ μ (measurable_finiteEval u) (measurable_finiteEval u),
    Measure.map_map (continuous_pair t).measurable
      ((measurable_finiteEval u).prodMap (measurable_finiteEval u))] at he
  rw [Measure.map_map (measurable_finiteEval u) (continuous_pair t).measurable]
  exact he

end Field

section Directions
variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {W : X → E} [CompleteSpace E]

/-- A Banach-valued centered Gaussian with the covariance of the
one-observation feature W. No coordinates are chosen. -/
structure Matching (q : Measure X) (W : X → E) (μ : Measure E) : Prop where
  measurable : Measurable W
  second : MemLp W 2 q
  center : ∫ x, W x ∂q = 0
  dual : ∀ L : StrongDual ℝ E, μ.map L = gaussianReal 0 Var[L ∘ W; q].toNNReal

namespace Matching

omit [SecondCountableTopology E] in
/-- Identify the whole limiting Gaussian by uniqueness of scalar CLTs.
The Banach-valued weak convergence is an input. -/
theorem of_clt (hiid : IsIIDSample q Xs P)
    (hm : Measurable W) (h₂ : MemLp W 2 q) (hc : ∫ x, W x ∂q = 0)
    (ht : TendstoInDistribution
      (fun n : ℕ => fun ω => (√n)⁻¹ • ∑ i ∈ Finset.range n, W (Xs i ω))
      atTop id (fun _ => P) μ) : Matching q W μ := by
  refine ⟨hm, h₂, hc, fun L => ?_⟩
  have he : ∫ x, L (W x) ∂q = 0 := by
    rw [L.integral_comp_comm (h₂.integrable (by norm_num)), hc, map_zero]
  have h₁ := ht.continuous_comp L.continuous
  have h₀ := centered_clt (L.continuous.measurable.comp hm) (h₂.continuousLinearMap_comp L) hiid
  simp only [Function.comp_def, he, mul_zero, sub_zero, id_eq, map_smul, map_sum,
    smul_eq_mul] at h₁ h₀
  exact (tendstoInDistribution_unique _ h₁ h₀).trans Measure.map_id

omit [CompleteSpace E] [SecondCountableTopology E] [IsProbabilityMeasure q]
  [IsProbabilityMeasure μ] in
theorem gaussian (h : Matching q W μ) : IsGaussian μ :=
  isGaussian_of_map_eq_gaussianReal fun L => ⟨_, _, h.dual L⟩

omit [CompleteSpace E] [SecondCountableTopology E] [IsProbabilityMeasure q]
  [IsProbabilityMeasure μ] in
theorem centered (h : Matching q W μ) (L : StrongDual ℝ E) : ∫ z, L z ∂μ = 0 := by
  have hh := integral_map L.continuous.measurable.aemeasurable
    (measurable_id.aestronglyMeasurable (μ := μ.map L))
  simp only [id_eq] at hh
  rw [← hh, h.dual]
  exact integral_id_gaussianReal

omit [IsProbabilityMeasure q] [IsProbabilityMeasure μ] in
theorem invariant (h : Matching q W μ) : Invariant μ := by
  have hg := h.gaussian
  exact fun t => Gaussian.rotation h.centered (cos_sq_add_sin_sq t)

omit [IsProbabilityMeasure μ] [SecondCountableTopology E] in
theorem vanishing (h : Matching q W μ) (L : StrongDual ℝ E) :
    (∀ᵐ z ∂μ, L z = 0) ↔ ∀ᵐ x ∂q, L (W x) = 0 := by
  have hg := h.gaussian
  have he : ∫ x, L (W x) ∂q = 0 := by
    rw [L.integral_comp_comm (h.second.integrable (by norm_num)), h.center, map_zero]
  have hv : Var[L; μ] = Var[L ∘ W; q] := by
    have ht := congrArg (fun ν => Var[id; ν]) (h.dual L)
    rw [variance_map aemeasurable_id L.continuous.measurable.aemeasurable,
      Function.id_comp, variance_id_gaussianReal, Real.coe_toNNReal _ (variance_nonneg _ _)] at ht
    exact ht
  constructor
  · intro h₀
    have hz := (variance_congr (X := L) (Y := 0) h₀).trans (variance_zero μ)
    rw [hv] at hz
    simpa only [he, Function.comp_apply] using
      ae_eq_integral_of_variance_eq_zero (h.second.continuousLinearMap_comp L) hz
  · intro h₀
    have hz := (variance_congr (X := L ∘ W) (Y := 0) h₀).trans (variance_zero q)
    rw [← hv] at hz
    simpa only [h.centered] using ae_eq_integral_of_variance_eq_zero
      (IsGaussian.memLp_dual μ L 2 (by simp)) hz

omit [IsProbabilityMeasure μ] in
/-- The directions of variation of the limiting Gaussian are specified
by the almost sure linear relations of the observed field. -/
theorem support_iff (h : Matching q W μ) (z : E) :
    z ∈ μ.support ↔ ∀ L : StrongDual ℝ E, (∀ᵐ x ∂q, L (W x) = 0) → L z = 0 := by
  have hg := h.gaussian
  constructor
  · intro hz L hL
    exact Measure.support_subset_of_isClosed (t := {y | L y = 0})
      (isClosed_eq L.continuous continuous_const) ((h.vanishing L).mpr hL) hz
  rw [Measure.mem_support_iff_forall]
  intro hz U hu
  obtain ⟨ε, hε, hh⟩ := Metric.mem_nhds_iff.mp hu
  refine lt_of_lt_of_le ?_ (measure_mono hh)
  by_contra! hn
  obtain ⟨L, hL, hL'⟩ := Gaussian.separate h.centered Metric.isOpen_ball
    (convex_ball z ε) (nonpos_iff_eq_zero.mp hn)
  exact (hL z (Metric.mem_ball_self hε)).ne (hz L ((h.vanishing L).mp hL'))

omit [IsProbabilityMeasure μ] in
theorem feature (h : Matching q W μ) : ∀ᵐ x ∂q, W x ∈ μ.support := by
  filter_upwards [ae_of_ae_map h.measurable.aemeasurable Measure.support_mem_ae] with x hx
  refine (h.support_iff _).mpr fun L hL => ?_
  exact Measure.support_subset_of_isClosed (μ := q.map W) (t := {z | L z = 0})
    (isClosed_eq L.continuous continuous_const)
    ((ae_map_iff h.measurable.aemeasurable
      (measurableSet_eq_fun L.continuous.measurable measurable_const)).mpr hL) hx

omit [IsProbabilityMeasure μ] in
theorem smul (h : Matching q W μ) {z : E} (hz : z ∈ μ.support) (a : ℝ) :
    a • z ∈ μ.support := by
  refine (h.support_iff _).mpr fun L hL => ?_
  rw [map_smul, (h.support_iff z).mp hz L hL, smul_zero]

end Matching
end Directions
end Rati.SLT.Phase.Rotation
