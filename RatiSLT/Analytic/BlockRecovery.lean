/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Blocks
import RatiSLT.Analytic.WBICRecovery
import RatiSLT.Analytic.QuadraticOrder

/-!
# Recovering the singular quadratic response with unknown references

Read the intercept from three posterior means on each of two adjacent
blocks and on their union. The references disappear separately for
each model. Under the standing assumptions of Wat09 the observable
difference has the law of the missing quadratic correction in the
limit, even for arbitrary relative sample sizes. In the limit it is
independent of the entire pooled field.

For the actual value on the first block there is an exact criterion.
Unless the contrast of the pair kernels vanishes almost everywhere,
the second block must be asymptotically larger than the first. This
criterion concerns this estimator. It is not a lower bound for all
possible inference procedures.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Real Set Function
open SingularLearningTheory Blocks

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {B : Basin q} {m : ℕ → ℕ}

/-- Powers for an intercept query on a block, evaluated in the
coordinates of that block. The default schedule needs only its length. -/
structure BlockQuery (X : Type*) where
  fine : ℕ × (ℕ → X) → ℝ
  coarse : ℕ × (ℕ → X) → ℝ
  ratio : ℝ

namespace BlockQuery

structure Valid (R : BlockQuery X) (q : Measure X) [IsProbabilityMeasure q] : Prop where
  probes : ProbeWindow (inProbability (Stream.law q)) R.fine R.coarse
  wbic : WBICWindow (inProbability (Stream.law q)) R.coarse
  pos : 0 < R.ratio
  ne : R.ratio ≠ 1
  left : ∀ n, AEMeasurable (fun ω => R.fine (n, ω)) (Stream.law q)
  right : ∀ n, AEMeasurable (fun ω => R.coarse (n, ω)) (Stream.law q)

def standard (α a r : ℝ) : BlockQuery X :=
  ⟨polynomialPower α, invLog a, r⟩

theorem valid_standard (q : Measure X) [IsProbabilityMeasure q] {α a r : ℝ}
    (ha : 0 < α) (ha' : α < 1) (hp : 0 < a) (hr : 0 < r) (hne : r ≠ 1) :
    (standard α a r).Valid q :=
  ⟨.mixed ha ha' (.logarithmic horizon hp), .logarithmic horizon hp, hr, hne,
    fun _ => by simp only [standard, polynomialPower]; exact aemeasurable_const,
    fun _ => by simp only [standard, invLog]; exact aemeasurable_const⟩

end BlockQuery

variable {R : BlockQuery X}

/-- Intercept from the readings on k, …, k+n−1. There is no input
parameter for the reference, an RLCT, a chart or a population integral. -/
def blockLevel (B : Basin q) (R : BlockQuery X) (Xs : ℕ → Ω → X) (k n : ℕ) (ω : Ω) :=
  B.measuredLevel Stream.obs R.fine R.coarse R.ratio (n, data Xs k ω)

/-- Estimate of the total reference loss on the first n observations
using only the pooled and pilot blocks. -/
def totalReading (B : Basin q) (R : BlockQuery X) (Xs : ℕ → Ω → X)
    (m : ℕ → ℕ) (n : ℕ) (ω : Ω) :=
  B.blockLevel R Xs 0 (n + m n) ω - B.blockLevel R Xs n (m n) ω

/-- Observable estimate of the absolute quadratic correction on a
target of size n, with the next m(n) observations as pilot. -/
def blockScore (B : Basin q) (R : BlockQuery X) (Xs : ℕ → Ω → X)
    (m : ℕ → ℕ) (n : ℕ) (ω : Ω) :=
  B.totalReading R Xs m n ω - B.blockLevel R Xs 0 n ω

omit [IsProbabilityMeasure P] in
theorem measurable_blockLevel (B : Basin q) (hiid : IsIIDSample q Xs P) (h : R.Valid q)
    (k n : ℕ) : AEMeasurable (B.blockLevel R Xs k n) P :=
  (B.measurable_readings (Stream.iid q) (h.left n) (h.right n) R.ratio).2
    |>.comp_quasiMeasurePreserving (preserves hiid k).quasiMeasurePreserving

omit [IsProbabilityMeasure P] in
theorem measurable_blockScore (B : Basin q) (hiid : IsIIDSample q Xs P) (h : R.Valid q)
    (m : ℕ → ℕ) (n : ℕ) : AEMeasurable (B.blockScore R Xs m n) P :=
  ((B.measurable_blockLevel hiid h _ _).sub (B.measurable_blockLevel hiid h _ _)).sub
    (B.measurable_blockLevel hiid h _ _)

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem total_slice (B : Basin q) (Xs : ℕ → Ω → X) (k n : ℕ) (ω : Ω) :
    n * B.fit Stream.obs (n, data Xs k ω) = -∑ i ∈ Finset.range n, B.reference (Xs (k+i) ω) := by
  by_cases hn : n = 0
  · simp [hn]
  exact mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr hn)

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem total_split (B : Basin q) (Xs : ℕ → Ω → X) (n k : ℕ) (ω : Ω) :
    ((n + k : ℕ) : ℝ) * B.fit Stream.obs (n+k, data Xs 0 ω) -
      k * B.fit Stream.obs (k, data Xs n ω) = n * B.fit Xs (n, ω) := by
  have he : n * B.fit Stream.obs (n, data Xs 0 ω) = n * B.fit Xs (n, ω) := by
    simp only [fit, empiricalNegativeLogLikelihood, Stream.obs, data, zero_add]
  rw [← he, total_slice, total_slice, total_slice, Finset.sum_range_add]
  simp only [zero_add, neg_add, add_sub_cancel_right]

namespace Atlas

variable (A : B.Atlas)

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem slice_field (Xs : ℕ → Ω → X) (k n : ℕ) (ω : Ω) :
    A.field Stream.obs (n, data Xs k ω) = sample A.innovation Xs k n ω := by
  rw [field_eq]
  rfl

theorem block_expansion (hiid : IsIIDSample q Xs P) (h : R.Valid q)
    (hm : Tendsto m atTop atTop) (k : ℕ → ℕ) :
    Tendsto (fun x : ℕ × Ω => B.blockLevel R Xs (k x.1) (m x.1) x.2 -
      (m x.1 * B.fit Stream.obs (m x.1, data Xs (k x.1) x.2) -
        A.varianceForm (sample A.innovation Xs (k x.1) (m x.1) x.2))) (inProbability P) (𝓝 0) := by
  have ht := (A.three_level (Stream.iid q) h.probes h.wbic h.pos h.ne).comp (slice hiid k hm)
  exact ht.congr fun x => by rw [comp_apply, blockLevel, quadraticScore, slice_field]

theorem total_expansion (hiid : IsIIDSample q Xs P) (h : R.Valid q)
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun x : ℕ × Ω => B.totalReading R Xs m x.1 x.2 - x.1 * B.fit Xs x -
      error A.covarianceForm A.innovation Xs m x.1 x.2) (inProbability P) (𝓝 0) := by
  have ht := (A.block_expansion hiid h (pooled_grows m) (fun _ => 0)).sub
    (A.block_expansion hiid h hm id)
  rw [sub_zero] at ht
  refine ht.congr fun x => ?_
  simp only [error, quadratic, covarianceForm_self, totalReading, id_eq]
  rw [← total_split B Xs x.1 (m x.1) x.2]
  ring

theorem score_expansion (hiid : IsIIDSample q Xs P) (h : R.Valid q)
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun x : ℕ × Ω => B.blockScore R Xs m x.1 x.2 - A.quadraticScore Xs x -
      error A.covarianceForm A.innovation Xs m x.1 x.2) (inProbability P) (𝓝 0) := by
  have ht := (A.total_expansion hiid h hm).sub
    (A.block_expansion hiid h tendsto_id (fun _ => 0))
  rw [sub_zero] at ht
  refine ht.congr fun x => ?_
  have hx : B.fit Stream.obs (x.1, data Xs 0 x.2) = B.fit Xs x := by
    simp only [fit, empiricalNegativeLogLikelihood, Stream.obs, data, zero_add]
  simp only [blockScore, id_eq, hx, sample_zero, quadraticScore, field_eq]
  ring

end Atlas

/-! ## A single contrast field for all competing basins -/

variable [Fintype I] {D : I → Basin q} {A : ∀ i, (D i).Atlas} {T : I → BlockQuery X}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]

/-- All observable contrasts on the same data. -/
def recovered (D : I → Basin q) (T : I → BlockQuery X) (Xs : ℕ → Ω → X)
    (m : ℕ → ℕ) (n : ℕ) (ω : Ω) := fun i => (D i).blockScore (T i) Xs m n ω

def quadratics (A : ∀ i, (D i).Atlas) (z : ChartSpace A) : I → ℝ :=
  fun i => (A i).varianceForm (z i)

def corrections (A : ∀ i, (D i).Atlas) (Xs : ℕ → Ω → X)
    (n : ℕ) (ω : Ω) := quadratics A (fields A Xs n ω)

omit [Fintype I] in
theorem continuous_quadratics (A : ∀ i, (D i).Atlas) : Continuous (quadratics A) :=
  continuous_pi fun i => (A i).varianceForm_continuous.comp (continuous_apply i)

omit [IsProbabilityMeasure P] [Fintype I] in
theorem measurable_recovered [Countable I] (hiid : IsIIDSample q Xs P) (ht : ∀ i, (T i).Valid q)
    (D : I → Basin q) (m : ℕ → ℕ) (n : ℕ) :
    AEMeasurable (recovered D T Xs m n) P :=
  AEMeasurable.of_eval fun i => (D i).measurable_blockScore hiid (ht i) m n

namespace ChartLaw

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem sample_innovation (A : ∀ i, (D i).Atlas) (Xs : ℕ → Ω → X)
    (k n : ℕ) (ω : Ω) (i : I) :
    sample (innovations A) Xs k n ω i = sample (A i).innovation Xs k n ω := by
  simp only [sample, Pi.smul_apply, Finset.sum_apply, innovations]

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem start (A : ∀ i, (D i).Atlas) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    sample (innovations A) Xs 0 n ω = fields A Xs n ω := by
  rw [sample_zero, fields_eq]

omit [IsProbabilityMeasure q] in
theorem start_limit (h : ChartLaw A Xs P μ) :
    TendstoInDistribution (sample (innovations A) Xs 0) atTop id (fun _ => P) μ :=
  h.limit.congr (fun n => .of_forall fun ω => (start A Xs n ω).symm) .rfl

omit [MeasurableSpace Ω] in
theorem error_coordinate (A : ∀ i, (D i).Atlas) (Xs : ℕ → Ω → X)
    (m : ℕ → ℕ) (n : ℕ) (ω : Ω) (i : I) :
    error (coordinate A i) (innovations A) Xs m n ω =
      error (A i).covarianceForm (A i).innovation Xs m n ω := by
  simp only [error, quadratic, coordinate_self, sample_innovation, Atlas.covarianceForm_self]

omit [MeasurableSpace Ω] in
theorem error_weighted (A : ∀ i, (D i).Atlas) (Xs : ℕ → Ω → X)
    (m : ℕ → ℕ) (n : ℕ) (ω : Ω) (c : I → ℝ) :
    error (weighted A c) (innovations A) Xs m n ω =
      ∑ i, c i * error (A i).covarianceForm (A i).innovation Xs m n ω := by
  simp only [error, quadratic, weighted_score, sample_innovation, Atlas.covarianceForm_self,
    mul_sub, Finset.sum_sub_distrib]

def bridge (A : ∀ i, (D i).Atlas) (Xs : ℕ → Ω → X) (m : ℕ → ℕ) (n : ℕ) (ω : Ω) :=
  Blocks.residual n (m n) (fields A Xs n ω) (sample (innovations A) Xs n (m n) ω)

variable (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
  (hm : Tendsto m atTop atTop) (ht : ∀ i, (T i).Valid q)

include hiid hm ht

theorem residual_score (A : ∀ i, (D i).Atlas) (i : I) :
    Tendsto (fun x : ℕ × Ω =>
      recovered D T Xs m x.1 x.2 i - quadratics A (bridge A Xs m x.1 x.2) i)
      (inProbability P) (𝓝 0) := by
  refine ((A i).score_expansion hiid (ht i) hm).congr' ?_
  filter_upwards [horizon.eventually (eventually_gt_atTop 0)] with x hx
  have hn : 0 < x.1 + m x.1 := Nat.add_pos_left hx _
  let W := innovations A
  have he := pythagoras (coordinate A i) (sample W Xs 0 x.1 x.2)
    (sample W Xs x.1 (m x.1) x.2) hn
  simp only [← pooled_eq, coordinate_self] at he
  simp only [W, start] at he
  rw [← error_coordinate A, error, quadratic, quadratic, coordinate_self, coordinate_self,
    start, ← sub_add_eq_sub_sub, recovered, quadratics, bridge, ← he]
  simp only [Atlas.quadraticScore, fields]
  ring

include h

omit [Fintype I] in
local instance jointBorel [Countable I] : BorelSpace (ChartSpace A × ChartSpace A) := by
  have : SecondCountableTopology (ChartSpace A) := inferInstance
  exact Prod.borelSpace

omit ht in
theorem independent_bridge :
    TendstoInDistribution (fun n ω => (fields A Xs (n + m n) ω, bridge A Xs m n ω))
      atTop id (fun _ => P) (μ.prod μ) := by
  exact (Blocks.joint hiid h.matching h.start_limit hm).congr
    (fun n => .of_forall fun ω => by simp only [bridge, start]) .rfl

/-- The output of all the block comparisons is asymptotically
independent of the pooled chart field. Correlations among the
different basins are retained within each of the two fields. -/
theorem block_joint :
    TendstoInDistribution (fun n ω =>
      (fields A Xs (n + m n) ω, recovered D T Xs m n ω)) atTop
      (fun z => (z.1, quadratics A z.2)) (fun _ => P) (μ.prod μ) := by
  have hl := h.independent_bridge hiid hm
  have hc : Continuous (fun z : ChartSpace A × ChartSpace A => (z.1, quadratics A z.2)) :=
    continuous_fst.prodMk ((continuous_quadratics A).comp continuous_snd)
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (hl.continuous_comp hc) ?_
    (fun n => ((hl.forall_aemeasurable n).fst.prodMk (measurable_recovered hiid ht D m n)))
  let e (x : ℕ × Ω) : ChartSpace A × (I → ℝ) :=
    (0, recovered D T Xs m x.1 x.2 - quadratics A (bridge A Xs m x.1 x.2))
  have he : Tendsto e (inProbability P) (𝓝 0) :=
    tendsto_const_nhds.prodMk_nhds (tendsto_pi_nhds.mpr (residual_score hiid hm ht A))
  convert! (tendsto_inProbability_iff (f := e) (a := 0)).mp he with n ω
  simp only [Pi.sub_apply, comp_apply, Prod.mk_sub_mk, sub_self, e]

/-- Recovery of the entire law, without assumptions on any reference
moments, reference matching, or relative block sizes. -/
theorem block_law :
    TendstoInDistribution (recovered D T Xs m) atTop (quadratics A) (fun _ => P) μ := by
  have hu := (h.block_joint hiid hm ht).continuous_comp continuous_snd
  refine ⟨measurable_recovered hiid ht D m, (continuous_quadratics A).measurable.aemeasurable,
    hu.tendsto.mono_right (le_of_eq (congrArg _ (Subtype.ext ?_)))⟩
  change (μ.prod μ).map (quadratics A ∘ Prod.snd) = μ.map (quadratics A)
  rw [← Measure.map_map (continuous_quadratics A).measurable measurable_snd,
    Measure.map_snd_prod, measure_univ, one_smul]

/-- Every linear contrast whose pair kernel is nonzero has an
absolutely continuous limit. -/
theorem block_density (c : I → ℝ)
    (hne : ¬ ∀ᵐ p ∂q.prod q, ∑ i, c i * (A i).pair.val p.1 p.2 = 0) :
    TendstoInDistribution (fun n ω => ∑ i, c i * recovered D T Xs m n ω i) atTop
      (fun z => weighted A c z z) (fun _ => P) μ ∧
      μ.map (fun z => weighted A c z z) ≪ volume := by
  have hc : Continuous (fun v : I → ℝ => ∑ i, c i * v i) := by fun_prop
  refine ⟨((h.block_law hiid hm ht).continuous_comp hc).congr (fun _ => .rfl)
    (.of_forall fun z => (weighted_score A c z).symm),
    (h.density_iff_kernel hiid _ (weighted_symm A c)).mpr ?_⟩
  simpa only [EventuallyEq, uncurry, weighted_kernel, Pi.zero_apply] using hne

/-- Is the absolute response of a signed contrast absent? This is
an equality on independent observation pairs. -/
def vanishes (A : ∀ i, (D i).Atlas) (c : I → ℝ) :=
  ∀ᵐ p ∂q.prod q, ∑ i, c i * (A i).pair.val p.1 p.2 = 0

omit hm ht in
theorem vanishes_iff (c : I → ℝ) :
    (∀ᵐ z ∂μ, weighted A c z z = 0) ↔ vanishes A c := by
  rw [h.zero_iff hiid _ (weighted_symm A c)]
  simp only [vanishes, EventuallyEq, uncurry, weighted_kernel, Pi.zero_apply]

/-- Any deterministic limit is zero, for any two growing blocks.
For instance, equal limiting corrections in law are insufficient for
a vanishing difference. The kernels must agree on the same data. -/
theorem degenerate_iff (c : I → ℝ) (d : ℝ) :
    Tendsto (fun x : ℕ × Ω => ∑ i, c i * recovered D T Xs m x.1 x.2 i)
      (inProbability P) (𝓝 d) ↔ vanishes A c ∧ d = 0 := by
  have hc : Continuous (fun v : I → ℝ => ∑ i, c i * v i) := by fun_prop
  have hl := ((h.block_law hiid hm ht).continuous_comp hc).congr (fun _ => .rfl)
    (T := fun z => weighted A c z z) (.of_forall fun z => (weighted_score A c z).symm)
  refine Iff.trans (deterministic hl d) ?_
  rw [← h.vanishes_iff hiid c]
  refine ⟨fun he => ?_, fun ⟨hz, hd⟩ => hd.symm ▸ hz⟩
  have h₀ : (0 : ChartSpace A) ∈ μ.support :=
    (h.matching.support_iff _).mpr fun l _ => l.map_zero
  have hd : weighted A c 0 0 = d :=
    Measure.support_subset_of_isClosed (t := {z | weighted A c z z = d})
      (isClosed_eq (quadratic_continuous _) continuous_const) he h₀
  have hd' : d = 0 := by rw [← hd, map_zero]
  exact ⟨hd' ▸ he, hd'⟩

/-- The two terms in the observation error separate. The first is
the error of estimating the three intercepts. The second is a known
geometric factor times a variable with an independent-copy limit. -/
theorem scaled_error (c : I → ℝ) :
    let L := weighted A c
    let Z := scaled L (innovations A) Xs m
    TendstoInDistribution Z atTop (gap L) (fun _ => P) (μ.prod μ) ∧
      Tendsto (fun x : ℕ × Ω => (∑ i, c i *
        (recovered D T Xs m x.1 x.2 i - corrections A Xs x.1 x.2 i)) -
          Blocks.share x.1 (m x.1) * Z x.1 x.2) (inProbability P) (𝓝 0) := by
  refine ⟨scaled_law hiid h.matching h.start_limit hm _, ?_⟩
  have he := tendsto_finsetSum Finset.univ (fun i _ =>
    ((A i).score_expansion hiid (ht i) hm).const_mul (c i))
  simp only [mul_zero, Finset.sum_const_zero] at he
  refine he.congr' ?_
  filter_upwards [horizon.eventually (eventually_gt_atTop 0)] with x hx
  rw [← error_eq _ _ _ _ hx, error_weighted, ← Finset.sum_sub_distrib]
  exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _

/-- Exact pilot threshold for recovering any fixed signed
combination on the initial data, including absolute responses. -/
theorem recover_iff (c : I → ℝ) :
    Tendsto (fun x : ℕ × Ω => ∑ i, c i *
        (recovered D T Xs m x.1 x.2 i - corrections A Xs x.1 x.2 i))
      (inProbability P) (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop ∨ vanishes A c := by
  obtain ⟨hl, he⟩ := h.scaled_error hiid hm ht c
  have hm' := modulate hl (fun n => Blocks.share_mem n (m n))
  rw [large_iff, gap_zero_iff h.matching, h.vanishes_iff hiid] at hm'
  rw [← hm']
  constructor
  · intro hu
    simpa only [sub_sub_cancel, sub_zero] using hu.sub he
  intro hu
  simpa only [sub_add_cancel, zero_add] using he.add hu

/-- Six posterior expectations recover the extensive reference loss
to oₚ(1) under exactly the same conditions. -/
theorem reference_iff (c : I → ℝ) :
    Tendsto (fun x : ℕ × Ω => ∑ i, c i *
        ((D i).totalReading (T i) Xs m x.1 x.2 - x.1 * (D i).fit Xs x))
      (inProbability P) (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop ∨ vanishes A c := by
  have hh := tendsto_finsetSum Finset.univ (fun i _ =>
    ((A i).total_expansion hiid (ht i) hm).const_mul (c i))
  simp only [mul_zero, Finset.sum_const_zero] at hh
  have he : Tendsto (fun x : ℕ × Ω =>
      (∑ i, c i * ((D i).totalReading (T i) Xs m x.1 x.2 - x.1 * (D i).fit Xs x)) -
        error (weighted A c) (innovations A) Xs m x.1 x.2) (inProbability P) (𝓝 0) := by
    refine hh.congr fun x => ?_
    rw [error_weighted, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => mul_sub _ _ _
  rw [← h.vanishes_iff hiid, ← Blocks.consistent_iff hiid h.matching h.start_limit hm]
  constructor
  · intro hu
    simpa only [sub_sub_cancel, sub_zero] using hu.sub he
  intro hu
  simpa only [sub_add_cancel, zero_add] using he.add hu

/-! ## Intrinsic single-model and pairwise formulations -/

omit h hiid hm ht in
theorem unit_vanishes [DecidableEq I] (A : ∀ i, (D i).Atlas) (i : I) :
    vanishes A (Pi.single i 1) ↔ uncurry (A i).pair.val =ᵐ[q.prod q] 0 := by
  simp [vanishes, Pi.single_apply, ite_mul, EventuallyEq, uncurry]

omit h hiid hm ht in
theorem pair_vanishes [DecidableEq I] (A : ∀ i, (D i).Atlas) (i j : I) :
    vanishes A (Pi.single i 1 - Pi.single j 1) ↔
      uncurry (A i).pair.val =ᵐ[q.prod q] uncurry (A j).pair.val := by
  simp [vanishes, Pi.single_apply, sub_mul, ite_mul, Finset.sum_sub_distrib, EventuallyEq,
    uncurry, sub_eq_zero]

omit h [Fintype I] in
/-- No matching references are needed for this cancellation test.
The two basins can even have different population losses. -/
theorem pair_iff [Finite I] (A : ∀ i, (D i).Atlas) (i j : I) (d : ℝ) :
    Tendsto (fun x : ℕ × Ω =>
      recovered D T Xs m x.1 x.2 i - recovered D T Xs m x.1 x.2 j)
      (inProbability P) (𝓝 d) ↔
      uncurry (A i).pair.val =ᵐ[q.prod q] uncurry (A j).pair.val ∧ d = 0 := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨_, _, h⟩ := chart_law A hiid
  have hv := h.degenerate_iff hiid hm ht (Pi.single i 1 - Pi.single j 1) d
  rw [pair_vanishes] at hv
  simpa only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] using hv

omit h [Fintype I] in
theorem pair_recovery_iff [Finite I] (A : ∀ i, (D i).Atlas) (i j : I) :
    Tendsto (fun x : ℕ × Ω =>
      (recovered D T Xs m x.1 x.2 i - recovered D T Xs m x.1 x.2 j) -
      ((A i).quadraticScore Xs x - (A j).quadraticScore Xs x))
      (inProbability P) (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop ∨
      uncurry (A i).pair.val =ᵐ[q.prod q] uncurry (A j).pair.val := by
  classical
  let _ := Fintype.ofFinite I
  obtain ⟨_, _, h⟩ := chart_law A hiid
  have hv := h.recover_iff hiid hm ht (Pi.single i 1 - Pi.single j 1)
  rw [pair_vanishes] at hv
  simp only [Pi.sub_apply, sub_mul, Finset.sum_sub_distrib, Pi.single_apply, ite_mul,
    zero_mul, one_mul, Finset.sum_ite_eq', Finset.mem_univ, ite_true] at hv
  refine (tendsto_congr' ?_).trans hv
  exact .of_forall fun x => sub_sub_sub_comm _ _ _ _

end ChartLaw

namespace Atlas
variable (A : B.Atlas) (hiid : IsIIDSample q Xs P) (hm : Tendsto m atTop atTop)
  (h : R.Valid q)

theorem pair_zero_iff : (uncurry A.pair.val =ᵐ[q.prod q] 0) ↔ A.pair.trace = 0 := by
  let F : Unit → Basin q := fun _ => B
  let T : ∀ i, (F i).Atlas := fun _ => A
  have hiid := Stream.iid q
  obtain ⟨_, _, g⟩ := chart_law T hiid
  have hs (x y : ChartSpace T) :
      ChartLaw.coordinate T () x y = ChartLaw.coordinate T () y x :=
    A.covarianceForm_symm _ _
  rw [← A.quadratic_zero_iff hiid]
  refine Iff.trans (g.zero_iff hiid (ChartLaw.coordinate T ()) hs).symm ?_
  have ht := g.limit.continuous_comp
    (ChartLaw.quadratic_continuous (ChartLaw.coordinate T ()))
  have he := deterministic ht 0
  simp only [comp_apply, ChartLaw.coordinate_self, id_eq] at he
  simp only [ChartLaw.coordinate_self]
  exact he.symm

include hiid hm h

/-- Nine posterior means recover the quadratic score on the first n
observations if and only if the pilot dominates the sample in size
or the quadratic form is degenerate. -/
theorem blockScore_iff :
    Tendsto (fun x : ℕ × Ω => B.blockScore R Xs m x.1 x.2 - A.quadraticScore Xs x)
      (inProbability P) (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop ∨ A.pair.trace = 0 := by
  let F : Unit → Basin q := fun _ => B
  let U : ∀ i, (F i).Atlas := fun _ => A
  obtain ⟨_, _, g⟩ := chart_law U hiid
  have he := g.recover_iff hiid hm (T := fun _ => R) (fun _ => h) (Pi.single () 1)
  rw [ChartLaw.unit_vanishes] at he
  rw [← A.pair_zero_iff]
  simp only [Fintype.sum_unique, Pi.single_eq_same, one_mul, PUnit.default_eq_unit] at he
  exact he

theorem totalReading_iff :
    Tendsto (fun x : ℕ × Ω => B.totalReading R Xs m x.1 x.2 - x.1 * B.fit Xs x)
      (inProbability P) (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop ∨ A.pair.trace = 0 := by
  let F : Unit → Basin q := fun _ => B
  let U : ∀ i, (F i).Atlas := fun _ => A
  obtain ⟨_, _, g⟩ := chart_law U hiid
  have he := g.reference_iff hiid hm (T := fun _ => R) (fun _ => h) (Pi.single () 1)
  rw [ChartLaw.unit_vanishes] at he
  rw [← A.pair_zero_iff]
  simp only [Fintype.sum_unique, Pi.single_eq_same, one_mul, PUnit.default_eq_unit] at he
  exact he

end Atlas
end Rati.SLT.Phase.Basin
