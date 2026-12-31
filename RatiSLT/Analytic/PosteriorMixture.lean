/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.SpatialSelection

/-!
# Mixtures of parameter posteriors and their observable support

A heterogeneous family of basins can be read in any common space
through continuous maps. The resulting posterior is a random mixture
whose masses and component laws are driven by the same sample. Its
limiting support is a union of images of leading local loci. Shared
images count only once, even across basins of different dimensions.
-/

noncomputable section
namespace Rati.SLT.Phase.WeakLaws

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped NNReal ENNReal

variable {I Y X : Type*} [Fintype I] [Nonempty I] [MeasurableSpace Y]

/- A continuous extension off the simplex is convenient for the
mapping theorem. Add a common positive amount if the total positive
part falls short of one, then normalize. -/
private def padded (p : I → ℝ) (i : I) :=
  max (p i) 0 + max (1 - ∑ j, max (p j) 0) 0

omit [Nonempty I] in
private theorem padded_nonneg (p : I → ℝ) (i : I) : 0 ≤ padded p i :=
  add_nonneg (le_max_right _ _) (le_max_right _ _)

private theorem padded_pos (p : I → ℝ) : 0 < ∑ i, padded p i := by
  rcases lt_or_ge (∑ i, max (p i) 0) 1 with h | h
  · exact Finset.sum_pos (fun i _ => add_pos_of_nonneg_of_pos
      (le_max_right _ _) (lt_max_of_lt_left (sub_pos.mpr h))) Finset.univ_nonempty
  exact zero_lt_one.trans_le (h.trans (Finset.sum_le_sum
    fun i _ => le_add_of_nonneg_right (le_max_right _ _)))

private def share (p : I → ℝ) (i : I) := padded p i / ∑ j, padded p j

private theorem share_nonneg (p : I → ℝ) (i : I) : 0 ≤ share p i :=
  div_nonneg (padded_nonneg _ _) (padded_pos _).le

private theorem share_sum (p : I → ℝ) : ∑ i, share p i = 1 := by
  unfold share
  rw [← Finset.sum_div, div_self (padded_pos _).ne']

private theorem share_cont (i : I) : Continuous (fun p : I → ℝ => share p i) := by
  have hc (j : I) : Continuous (fun p : I → ℝ => padded p j) := by
    unfold padded
    fun_prop
  exact (hc i).div (continuous_finsetSum _ fun j _ => hc j) (fun p => (padded_pos p).ne')

omit [Nonempty I] in
private theorem share_eq {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) :
    share p = p := by
  have he (i : I) : padded p i = p i := by
    simp only [padded, max_eq_left (hp _), hs, sub_self, max_self, add_zero]
  ext i
  simp only [share, he, hs, div_one]

/-- The finite mixture, continuously extended to arbitrary real
vectors. On probability vectors the weights are unchanged. -/
def combine (p : I → ℝ) (μ : I → ProbabilityMeasure Y) : ProbabilityMeasure Y :=
  ⟨∑ i, (share p i).toNNReal • (μ i : Measure Y), by
    constructor
    simp only [sum_apply, smul_apply, measure_univ, ENNReal.smul_one,
      ← ENNReal.ofNNReal_finsetSum, ← Real.toNNReal_sum_of_nonneg (fun i _ => share_nonneg p i),
      share_sum, Real.toNNReal_one, ENNReal.coe_one]⟩

theorem combine_eq {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (μ : I → ProbabilityMeasure Y) :
    (combine p μ : Measure Y) = ∑ i, (p i).toNNReal • (μ i : Measure Y) := by
  simp only [combine, ProbabilityMeasure.coe_mk, share_eq hp hs]

variable [TopologicalSpace Y] [BorelSpace Y]

private theorem combine_integral' (p : I → ℝ) (μ : I → ProbabilityMeasure Y)
    (g : BoundedContinuousFunction Y ℝ) :
    ∫ y, g y ∂(combine p μ : Measure Y) =
      ∑ i, share p i * ∫ y, g y ∂(μ i : Measure Y) := by
  simp only [combine, ProbabilityMeasure.coe_mk]
  rw [integral_finsetSum_measure (fun i _ => g.integrable _)]
  simp only [integral_smul_nnreal_measure, NNReal.smul_def, smul_eq_mul,
    Real.coe_toNNReal _ (share_nonneg p _)]

theorem combine_integral {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (μ : I → ProbabilityMeasure Y) (g : BoundedContinuousFunction Y ℝ) :
    ∫ y, g y ∂(combine p μ : Measure Y) =
      ∑ i, p i * ∫ y, g y ∂(μ i : Measure Y) := by
  rw [combine_integral', share_eq hp hs]

theorem continuous_combine :
    Continuous (fun x : (I → ℝ) × (I → ProbabilityMeasure Y) => combine x.1 x.2) := by
  apply ProbabilityMeasure.continuous_iff_forall_continuous_integral.mpr
  intro g
  simp_rw [combine_integral']
  exact continuous_finsetSum _ fun i _ =>
    ((share_cont i).comp continuous_fst).mul
      ((ProbabilityMeasure.continuous_integral_boundedContinuousFunction g).comp
        ((continuous_apply i).comp continuous_snd))

omit [BorelSpace Y] in
/-- Positive-weight components contribute their full supports. -/
theorem combine_support [SecondCountableTopology Y] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (μ : I → ProbabilityMeasure Y) :
    (combine p μ : Measure Y).support = ⋃ i, ⋃ (_ : 0 < p i), (μ i : Measure Y).support := by
  rw [combine_eq hp hs]
  apply Subset.antisymm
  · have hc : IsClosed (⋃ i, ⋃ (_ : 0 < p i), (μ i : Measure Y).support) :=
      isClosed_iUnion_of_finite fun i => isClosed_iUnion_of_finite fun _ =>
        Measure.isClosed_support
    refine Measure.support_subset_of_isClosed hc ?_
    rw [mem_ae_iff, sum_apply]
    refine Finset.sum_eq_zero fun i _ => ?_
    rw [smul_apply]
    rcases (hp i).eq_or_lt with h | h
    · simp [← h]
    have he : (μ i : Measure Y).support ⊆ ⋃ j, ⋃ (_ : 0 < p j), (μ j : Measure Y).support :=
      fun y hy => mem_iUnion.mpr ⟨i, mem_iUnion.mpr ⟨h,hy⟩⟩
    rw [measure_mono_null (compl_subset_compl.mpr he) Measure.measure_compl_support, smul_zero]
  · refine iUnion_subset fun i => iUnion_subset fun hi => ?_
    have ht : (μ i : Measure Y) ≪ (p i).toNNReal • (μ i : Measure Y) :=
      Measure.absolutelyContinuous_smul (c := ((p i).toNNReal : ℝ≥0∞))
        (by positivity)
    exact ht.support_mono.trans (Measure.support_mono
      (Finset.single_le_sum (f := fun j => (p j).toNNReal • (μ j : Measure Y))
        (fun j _ => bot_le) (Finset.mem_univ i)))

omit [Fintype I] [Nonempty I] in
theorem support_image [T2Space Y] [MeasurableSpace X] [TopologicalSpace X] [BorelSpace X]
    [SecondCountableTopology X] (μ : ProbabilityMeasure X) (hc : IsCompact (μ : Measure X).support)
    {f : X → Y} (hf : Continuous f) :
    (μ.map f : Measure Y).support = f '' (μ : Measure X).support := by
  rw [ProbabilityMeasure.toMeasure_map]
  have hs := (hc.image hf).isClosed
  apply Subset.antisymm
  · apply Measure.support_subset_of_isClosed hs
    refine (ae_map_iff hf.aemeasurable hs.measurableSet).mpr ?_
    filter_upwards [Measure.support_mem_ae (μ := (μ : Measure X))] with x hx
    exact ⟨x,hx,rfl⟩
  rintro _ ⟨x,hx,rfl⟩
  rw [Measure.support_eq_forall_isOpen]
  intro s h ho
  rw [Measure.map_apply hf.measurable ho.measurableSet]
  exact (Measure.mem_support_iff_forall x).mp hx _ (hf.continuousAt (ho.mem_nhds h))

end Rati.SLT.Phase.WeakLaws

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function
open WeakLaws Gibbs
attribute [local instance] WeakLaws.weakMetric WeakLaws.secondCountable WeakLaws.borelSpace

variable {I X Ω Ω' Y : Type*} [Fintype I] [Nonempty I]
  [MeasurableSpace X] {q : Measure X} (D : I → Basin q) (a : I)
  (A : ∀ i, (D i).Atlas) [MetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]
  (f : ∀ i, C((Fin (D i).d → ℝ), Y))

/-- Sample a label from p, then a parameter from its conditional law,
then apply the corresponding observation map. -/
def readMixture (p : I → ℝ) (μ : Locations D) : ProbabilityMeasure Y :=
  combine p fun i => (μ i).map (f i)

theorem observed_continuous :
    Continuous (fun x : (I → ℝ) × Locations D => readMixture D f x.1 x.2) :=
  by
    have h : Continuous (fun μ : Locations D => fun i => (μ i).map (f i)) :=
      continuous_pi fun i => (ProbabilityMeasure.continuous_map (f i).continuous).comp
        (continuous_apply i)
    let k (x : (I → ℝ) × Locations D) := (x.1, fun i => (x.2 i).map (f i))
    have hk : Continuous k := continuous_fst.prodMk (h.comp continuous_snd)
    have he := (continuous_combine (I := I) (Y := Y)).comp hk
    exact he

theorem observed_integral {p : I → ℝ} (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1)
    (μ : Locations D) (g : BoundedContinuousFunction Y ℝ) :
    ∫ y, g y ∂(readMixture D f p μ : Measure Y) =
      ∑ i, p i * ∫ w, g (f i w) ∂(μ i : Measure (Fin (D i).d → ℝ)) := by
  rw [readMixture, combine_integral hp hs]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [ProbabilityMeasure.toMeasure_map,
    integral_map (f i).continuous.aemeasurable g.continuous.aestronglyMeasurable]


variable [SecondCountableTopology Y]

/-- Support of any mixture of projected limiting parameter kernels.
This formula applies at coexistence as well as after selection. -/
theorem observed_support [IsProbabilityMeasure q] {p : I → ℝ}
    (hp : ∀ i, 0 ≤ p i) (hs : ∑ i, p i = 1) (z : ChartSpace A) :
    (readMixture D f p (fun i => (A i).kernel (z i)) : Measure Y).support =
      ⋃ i, ⋃ (_ : 0 < p i), f i '' (Modification.original (D i)).peak := by
  rw [readMixture, combine_support hp hs]
  refine iUnion_congr fun i => iUnion_congr fun _ => ?_
  have hc := ((Modification.original (D i)).peak_geometry
    (Modification.classified (D i))).1
  rw [support_image _ (by rwa [(A i).kernel_support]) (f i).continuous, (A i).kernel_support]

variable [SigmaCompactSpace Y] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {P : Measure Ω} [IsProbabilityMeasure P] {Q : Measure Ω'} [IsProbabilityMeasure Q]
  {b : ℕ × Ω → ℝ} {β : ℝ} {Xs : ℕ → Ω → X}

/-- Any joint weak limit of weights and conditional parameter laws
gives the posterior law of the observation, with weights retained. -/
theorem observed_law {p : ℕ → Ω → I → ℝ} {μ : ℕ → Ω → Locations D}
    {w : Ω' → I → ℝ} {ν : Ω' → Locations D}
    (h : TendstoInDistribution (fun n ω => (p n ω, μ n ω)) atTop
      (fun ω => (w ω, ν ω)) (fun _ => P) Q) :
    TendstoInDistribution (fun n ω => (p n ω, readMixture D f (p n ω) (μ n ω))) atTop
      (fun ω => (w ω, readMixture D f (w ω) (ν ω))) (fun _ => P) Q :=
  h.continuous_comp (continuous_fst.prodMk (observed_continuous D f))

variable [IsProbabilityMeasure q]

namespace TiltProfile

variable (u : TiltProfile I)

/-- The empirical pooled posterior of the observation. -/
def pooled (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) : ProbabilityMeasure Y :=
  readMixture D f (u.result D b Xs n ω).1 (locations D (fun _ => b) Xs n ω)

/-- The limiting pooled posterior, using the scalar readings and
the joint chart field. -/
def pooledLimit (β : ℝ) (Z : I ⊕ I → ℝ) (W : ChartSpace A) : ProbabilityMeasure Y :=
  readMixture D f (u.law D β Z).1 (kernels A (fun _ => β) W)

omit [SecondCountableTopology Y] [SigmaCompactSpace Y] [MeasurableSpace Ω] in
/-- Exact finite-sample check. Integrating a mark against the observed
law is the ratio of tilted sums of the raw marked and unmarked
likelihood integrals, including all model and parameter priors. -/
theorem pooled_integral {Xs : ℕ → Ω → X} {n : ℕ} {ω : Ω}
    (hv : ∀ i, (D i).Valid Xs (n, ω)) (b : ℕ × Ω → ℝ) (g : BoundedContinuousFunction Y ℝ) :
    let x := (n, ω)
    let p := fun i => exp (u.bonus n (b x) i + u.mass i)
    (∫ y, g y ∂(u.pooled D f b Xs n ω : Measure Y)) =
      (∑ i, p i * evidence (D i).p (D i).W ((⇑g ∘ ⇑(f i)) * (D i).φ) (b x) Xs n ω) /
        ∑ i, p i * evidence (D i).p (D i).W (D i).φ (b x) Xs n ω := by
  let x := (n, ω)
  let p := fun i => exp (u.bonus n (b x) i + u.mass i)
  let z := fun i => evidence (D i).p (D i).W (D i).φ (b x) Xs n ω
  have hp (i) : 0 < z i := (Modification.original (D i)).value_pos (hv i) (b x)
  have he (i) : exp (-(u.costs D b Xs x i)) = p i * z i := by
    change exp (-(-log (z i) - u.bonus n (b x) i - u.mass i)) = _
    rw [show -(-log (z i) - u.bonus n (b x) i - u.mass i) =
      (u.bonus n (b x) i + u.mass i) + log (z i) by ring, exp_add, exp_log (hp i)]
  let m := posterior (u.costs D b Xs x)
  dsimp only [pooled, result, locations]
  rw [observed_integral D f m.nonneg m.sum_eq_one]
  have hw (i) : m i = p i * z i / ∑ j, p j * z j := by
    simp only [m, posterior_apply, he]
  rw [Finset.sum_div]
  refine Finset.sum_congr rfl fun i _ => ?_
  erw [hw, (D i).parameterLaw_test (hv i)]
  rw [temperedCost, div_mul_eq_mul_div, mul_assoc, mul_div_cancel₀ _ (hp i).ne']
  rfl

omit [SigmaCompactSpace Y] in
/-- The observation support on any realized face is exactly the
union of observed leading loci of its surviving labels. -/
theorem pooled_support (β : ℝ) (Z : I ⊕ I → ℝ) (W : ChartSpace A) :
    (u.pooledLimit D A f β Z W : Measure Y).support =
      ⋃ i, ⋃ (_ : i ∈ u.winners D β Z), f i '' (Modification.original (D i)).peak := by
  have hs := Layer.exist (u.layers D) univ_nonempty (Z, β)
  have ht : ∑ i, (u.law D β Z).1 i = 1 := Gibbs.total hs _
  have hp (i) : 0 ≤ (u.law D β Z).1 i := Gibbs.nonneg ..
  have h := observed_support D A f hp ht (fun i => √β • W i)
  simp only [u.positive_iff D] at h
  exact h

/-- The conditional posterior of any continuous observation
converges jointly with the weights and centered free energy. -/
theorem pooled_law
    (hiid : IsIIDSample q Xs P) (hint : ∀ i, Integrable (D i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (D a)) 2 q) (hβ : 0 < β)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P) (hb : Tendsto b (inProbability P) (𝓝 β))
    {Z : Ω' → I ⊕ I → ℝ} {W : Ω' → ChartSpace A}
    (h : TendstoInDistribution (fun n ω => (readings D a b Xs n ω, fields A Xs n ω))
      atTop (fun ω => (Z ω, W ω)) (fun _ => P) Q) :
    TendstoInDistribution (fun n ω => (u.result D b Xs n ω, u.pooled D f b Xs n ω)) atTop
      (fun ω => (u.law D β (Z ω), u.pooledLimit D A f β (Z ω) (W ω))) (fun _ => P) Q := by
  let k := fun x : ((I → ℝ) × ℝ) × Locations D => (x.1, readMixture D f x.1.1 x.2)
  have hc' : Continuous (fun x : ((I → ℝ) × ℝ) × Locations D => (x.1.1, x.2)) :=
    continuous_fst.fst.prodMk continuous_snd
  have hg := (observed_continuous D f).comp hc'
  have hc : Continuous k := continuous_fst.prodMk hg
  have he := (u.select_locations D a A hiid hint h₂ hβ hm hb h).continuous_comp hc
  exact he

end TiltProfile

/-- A cooling limit for arbitrary jointly sampled basin weights.
In particular, at the square-root transition the observation law
is a mixture of deterministic location laws with Gaussian-driven
weights. No product assumption on the evidence fluctuations is used. -/
theorem observed_cooling (hiid : IsIIDSample q Xs P)
    {p : ℕ → Ω → I → ℝ} {w : Ω' → I → ℝ}
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hb : Tendsto b (inProbability P) (𝓝 0))
    (ht : Tendsto (fun x => x.1 * b x) (inProbability P) atTop)
    (h : TendstoInDistribution p atTop w (fun _ => P) Q) :
    TendstoInDistribution (fun n ω => (p n ω, readMixture D f (p n ω)
      (locations D (fun _ => b) Xs n ω))) atTop
        (fun ω => (w ω, readMixture D f (w ω) fun i => (A i).kernel 0)) (fun _ => P) Q :=
  observed_law D f (p := p) (w := w)
    (μ := locations D (fun _ => b) Xs) (ν := fun _ i => (A i).kernel 0)
    (cooling_joint D A hiid (fun _ => hm) (fun _ => hb) (fun _ => ht) h)

end Rati.SLT.Phase.Basin
