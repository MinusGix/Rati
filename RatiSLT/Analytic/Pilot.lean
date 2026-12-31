/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.BlockRecovery
import RatiSLT.Analytic.Thermodynamics

/-!
# A fixed-temperature pilot

The difference of just two exact posterior means, on a pool and on
the pilot alone, can isolate total log loss at an unknown reference.
All temperatures are positive constants. Different basins need not
share a temperature or a model dimension.

For each fixed contrast we determine the limiting error distribution
at every relative size and the criterion for consistent measurement,
including oscillating ratios. With a dominating pilot, three more
queries on the target data recover its absolute quadratic response.
-/

noncomputable section
namespace Rati.SLT.Phase

open MeasureTheory ProbabilityTheory Filter Topology Set Function Real SingularLearningTheory

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {m : ℕ → ℕ}

namespace Blocks

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]
  {μ : Measure E} [IsProbabilityMeasure μ] {W : X → E} {g : E → ℝ}

/-- Limiting difference between the pooled and pilot readings. -/
def increment (g : E → ℝ) (r : ℝ) (z : E × E) := g (rotate r z).1 - g z.2

def contrast (g : E → ℝ) (W : X → E) (Xs : ℕ → Ω → X) (m : ℕ → ℕ) (n : ℕ) (ω : Ω) :=
  g (sample W Xs 0 (n + m n) ω) - g (sample W Xs n (m n) ω)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem continuous_increment (hg : Continuous g) :
    Continuous (fun p : (E × E) × ℝ => increment g p.2 p.1) :=
  (hg.comp continuous_rotate.fst).sub (hg.comp continuous_fst.snd)

theorem increment_zero (h : Rotation.Matching q W μ) (hg : Continuous g)
    {r : ℝ} (hr : r ≠ 0) (he : ∀ᵐ z ∂μ.prod μ, increment g r z = 0) :
    ∀ᵐ z ∂μ, g z = g 0 := by
  have hz : (0 : E) ∈ μ.support := (h.support_iff 0).mpr fun L _ => map_zero L
  have hc : Continuous (increment g r) :=
    (continuous_increment hg).comp (continuous_id.prodMk continuous_const)
  have hu : ∀ᵐ x ∂μ, increment g r (x, 0) = 0 := by
    filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
    exact Measure.support_subset_of_isClosed (μ := μ)
      (t := {y | increment g r (x, y) = 0})
      (isClosed_eq (hc.comp (continuous_const.prodMk continuous_id)) continuous_const) hx hz
  filter_upwards [Measure.support_mem_ae] with z h'
  have h0 := Measure.support_subset_of_isClosed (μ := μ)
    (t := {x | increment g r (x, 0) = 0})
    (isClosed_eq (hc.comp (continuous_id.prodMk continuous_const)) continuous_const) hu
    (h.smul h' r⁻¹)
  simpa [increment, rotate, smul_smul, hr, sub_eq_zero] using h0

variable (hiid : IsIIDSample q Xs P) (h : Rotation.Matching q W μ)
  (hl : TendstoInDistribution (sample W Xs 0) atTop id (fun _ => P) μ)
  (hm : Tendsto m atTop atTop) (hg : Continuous g)
include hiid h hl hm hg

omit [CompleteSpace E] in
theorem contrast_limit {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {r : ℝ}
    (hr : Tendsto (fun n => share (φ n) (m (φ n))) atTop (𝓝 r)) :
    TendstoInDistribution (fun n => contrast g W Xs m (φ n)) atTop (increment g r)
      (fun _ => P) (μ.prod μ) := by
  have hp := pair_limit hiid h.measurable hl hm
  have ht := (scalar (along hp hφ) hr).continuous_comp (continuous_increment hg)
  refine ht.congr (fun n => .of_forall fun ω => ?_) .rfl
  rcases eq_or_ne (φ n + m (φ n)) 0 with he | he
  · have hn : φ n = 0 := by omega
    have hm' : m 0 = 0 := by rw [hn] at he; omega
    simp [contrast, increment, pair, rotate, sample, hn, hm']
  simp only [comp_apply, increment, rotate, pair, contrast, other_share (Nat.pos_of_ne_zero he),
    pooled_eq W Xs (φ n) (m (φ n))]

/-- A general nonlinear pilot criterion, including cases where the
scale of the error does not factor multiplicatively. -/
theorem contrast_iff :
    Tendsto (fun x : ℕ × Ω => contrast g W Xs m x.1 x.2) (inProbability P) (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop ∨ (∀ᵐ z ∂μ, g z = g 0) := by
  rw [← large_iff]
  constructor
  · intro ht
    by_cases h0 : Tendsto (fun n => share n (m n)) atTop (𝓝 0)
    · exact Or.inl h0
    right
    rw [Metric.tendsto_nhds] at h0
    push Not at h0
    obtain ⟨ε, he, hε⟩ := h0
    obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop hε
    obtain ⟨a, _, ψ, hψ, ha⟩ := isCompact_Icc.tendsto_subseq
      (x := fun n => share (φ n) (m (φ n))) (fun n => share_mem _ _)
    have hp : 0 < a := he.trans_le (ge_of_tendsto ha (.of_forall fun n => by
      simpa only [comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (share_mem _ _).1]
        using hh (ψ n)))
    have hk := hφ.tendsto_atTop.comp hψ.tendsto_atTop
    have hc := contrast_limit hiid h hl hm hg hk ha
    have ht' := ht.comp (transfer (T := fun _ => id) (P := P) (Q := P)
      (fun _ => MeasurePreserving.id _) hk)
    exact increment_zero h hg hp.ne' ((deterministic hc 0).mp ht')
  rintro (hr | hz)
  · exact (deterministic (contrast_limit hiid h hl hm hg tendsto_id hr) 0).mpr
      (.of_forall fun z => by simp [increment, rotate, other])
  have hp := (along hl (pooled_grows m)).continuous_comp hg
  have hs := (pair_limit hiid h.measurable hl hm).continuous_comp (hg.comp continuous_snd)
  have he : ∀ᵐ z ∂μ.prod μ, g z.2 = g 0 := Measure.quasiMeasurePreserving_snd.ae hz
  have hu := ((deterministic hp (g 0)).mpr hz).sub ((deterministic hs (g 0)).mpr he)
  rw [sub_self] at hu
  exact hu

end Blocks

namespace Basin
open Blocks

variable {B : Basin q} {β : ℝ} {R : BlockQuery X}

/-- Total reference loss of the first n data points estimated with a
single positive inverse temperature. -/
def pilotReading (B : Basin q) (Xs : ℕ → Ω → X) (m : ℕ → ℕ) (β : ℝ) (n : ℕ) (ω : Ω) :=
  B.wbic Stream.obs (n+m n, data Xs 0 ω) β - B.wbic Stream.obs (m n, data Xs n ω) β

/-- Five posterior means suffice for an absolute quadratic reading. -/
def fiveReading (B : Basin q) (R : BlockQuery X) (Xs : ℕ → Ω → X) (m : ℕ → ℕ)
    (β : ℝ) (n : ℕ) (ω : Ω) :=
  B.pilotReading Xs m β n ω - B.blockLevel R Xs 0 n ω

omit [IsProbabilityMeasure P] in
theorem measurable_pilotReading (B : Basin q) (hiid : IsIIDSample q Xs P) (m : ℕ → ℕ)
    (β : ℝ) (n : ℕ) : AEMeasurable (B.pilotReading Xs m β n) P := by
  have hw (k : ℕ) := B.measurable_wbic (Stream.iid q) k
    (aemeasurable_const (b := β))
  exact ((hw (n+m n)).comp_quasiMeasurePreserving (preserves hiid 0).quasiMeasurePreserving).sub
    ((hw (m n)).comp_quasiMeasurePreserving (preserves hiid n).quasiMeasurePreserving)

namespace Atlas
variable (A : B.Atlas)

theorem pilot_expansion (hiid : IsIIDSample q Xs P) (hm : Tendsto m atTop atTop)
    (hp : 0 < β) :
    Tendsto (fun x : ℕ × Ω => B.pilotReading Xs m β x.1 x.2 - x.1 * B.fit Xs x -
      Blocks.contrast (A.terminalMoment 1 β) A.innovation Xs m x.1 x.2)
      (inProbability P) (𝓝 0) := by
  have ht := A.training_terminal (Stream.iid q) hp (b := fun _ => β) tendsto_const_nhds
  have he := (ht.comp (slice hiid (fun _ => 0) (pooled_grows m))).sub
    (ht.comp (slice hiid id hm))
  rw [sub_zero] at he
  refine he.congr fun x => ?_
  simp only [pilotReading, wbic, Blocks.contrast, comp_apply, id_eq, slice_field]
  rw [← total_split B Xs x.1 (m x.1) x.2]
  ring

theorem five_expansion (hiid : IsIIDSample q Xs P) (m : ℕ → ℕ)
    (β : ℝ) (hr : R.Valid q) :
    Tendsto (fun x : ℕ × Ω => B.fiveReading R Xs m β x.1 x.2 - A.quadraticScore Xs x -
      (B.pilotReading Xs m β x.1 x.2 - x.1 * B.fit Xs x))
        (inProbability P) (𝓝 0) := by
  refine (A.block_expansion hiid hr tendsto_id (fun _ => 0)).neg.congr fun x => ?_
  have he : B.fit Stream.obs (x.1, data Xs 0 x.2) = B.fit Xs x := by
    simp [fit, empiricalNegativeLogLikelihood, data, Stream.obs]
  simp only [fiveReading, quadraticScore, id_eq, he, sample_zero, field_eq]
  ring

end Atlas

namespace ChartLaw

variable {I : Type*} [Fintype I] {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ] {b : I → ℝ}

/-- The limiting thermal response of a signed contrast. -/
def meanLoss (A : ∀ i, (D i).Atlas) (b c : I → ℝ) (z : ChartSpace A) :=
  ∑ i, c i * (A i).terminalMoment 1 (b i) (z i)

omit [IsProbabilityMeasure q] in
theorem continuous_meanLoss (A : ∀ i, (D i).Atlas) (hp : ∀ i, 0 < b i) (c : I → ℝ) :
    Continuous (meanLoss A b c) := by
  refine continuous_finsetSum _ (fun i _ => continuous_const.mul ?_)
  exact ((A i).continuous_terminalMoment 1 (hp i)).comp (continuous_apply i)

/-- An error variable for analysis only. The observable pilotReading
requires no reference. -/
def pilotError (D : I → Basin q) (Xs : ℕ → Ω → X) (m : ℕ → ℕ) (b c : I → ℝ)
    (n : ℕ) (ω : Ω) :=
  ∑ i, c i * ((D i).pilotReading Xs m (b i) n ω - n * (D i).fit Xs (n, ω))

omit [IsProbabilityMeasure P] in
theorem measurable_pilotError (hiid : IsIIDSample q Xs P) (D : I → Basin q)
    (m : ℕ → ℕ) (b c : I → ℝ) (n : ℕ) : AEMeasurable (pilotError D Xs m b c n) P := by
  refine Finset.aemeasurable_fun_sum _ (fun i _ => ?_)
  exact ((measurable_pilotReading (D i) hiid _ _ _).sub
    (((D i).measurable_fit hiid n).aemeasurable.const_mul (n : ℝ))).const_mul _

variable (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
  (hm : Tendsto m atTop atTop) (hp : ∀ i, 0 < b i)

include hiid hp h

theorem thermal_joint {v : I → ℕ × Ω → ℝ}
    (hv : ∀ i, Tendsto (v i) (inProbability P) (𝓝 (b i)))
    (ha : ∀ i n, AEMeasurable (fun ω => v i (n, ω)) P) :
    TendstoInDistribution (fun n ω => (fields A Xs n ω,
      fun i => (D i).training Xs (n, ω) (v i (n, ω)))) atTop
      (fun z => (z, fun i => (A i).terminalMoment 1 (b i) (z i))) (fun _ => P) μ := by
  refine h.extend (continuous_pi fun i =>
    ((A i).continuous_terminalMoment 1 (hp i)).comp (continuous_apply i))
    (fun n => AEMeasurable.of_eval fun i => ?_) fun i =>
      (A i).training_terminal hiid (hp i) (hv i)
  have hw := (D i).measurable_wbic hiid n (ha i n)
  exact (hw.sub (((D i).measurable_fit hiid n).aemeasurable.const_mul (n : ℝ))).congr
    (.of_forall fun ω => by simp only [Pi.sub_apply, wbic, add_sub_cancel_left])

include hm

omit h in
theorem pilot_approximation (A : ∀ i, (D i).Atlas) (c : I → ℝ) :
    Tendsto (fun x : ℕ × Ω => pilotError D Xs m b c x.1 x.2 -
      Blocks.contrast (meanLoss A b c) (innovations A) Xs m x.1 x.2)
      (inProbability P) (𝓝 0) := by
  have ht := tendsto_finsetSum Finset.univ fun i _ =>
    ((A i).pilot_expansion hiid hm (hp i)).const_mul (c i)
  simp only [mul_zero, Finset.sum_const_zero] at ht
  refine ht.congr fun x => ?_
  simp only [pilotError, Blocks.contrast, meanLoss, sample_innovation, mul_sub,
    Finset.sum_sub_distrib]

/-- Exact weak error law along every convergent ratio subsequence. -/
theorem pilot_law (c : I → ℝ) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) {r : ℝ}
    (hr : Tendsto (fun n => Blocks.share (φ n) (m (φ n))) atTop (𝓝 r)) :
    TendstoInDistribution (fun n => pilotError D Xs m b c (φ n)) atTop
      (increment (meanLoss A b c) r) (fun _ => P) (μ.prod μ) := by
  have hc := contrast_limit hiid h.matching h.start_limit hm
    (continuous_meanLoss A hp c) hφ hr
  have ht := (pilot_approximation hiid hm hp A c).comp
    (Blocks.transfer (T := fun _ => id) (P := P) (Q := P)
      (fun _ => MeasurePreserving.id _) hφ)
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ hc
    (tendsto_inProbability_iff.mp ht) (fun n => measurable_pilotError hiid _ _ _ _ _)

/-- Exact criterion, with the same temperatures on the pooled and
pilot samples and arbitrary temperature differences across basins. -/
theorem pilot_iff (c : I → ℝ) :
    Tendsto (fun x : ℕ × Ω => pilotError D Xs m b c x.1 x.2) (inProbability P) (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop ∨
        (∀ᵐ z ∂μ, meanLoss A b c z = meanLoss A b c 0) := by
  rw [← contrast_iff hiid h.matching h.start_limit hm (continuous_meanLoss A hp c)]
  have he := pilot_approximation hiid hm hp A c
  constructor
  · intro ht
    simpa only [sub_sub_cancel, sub_zero] using ht.sub he
  intro ht
  simpa only [sub_add_cancel, zero_add] using he.add ht

theorem five_iff (c : I → ℝ) {T : I → BlockQuery X} (ht : ∀ i, (T i).Valid q) :
    Tendsto (fun x : ℕ × Ω => ∑ i, c i *
        ((D i).fiveReading (T i) Xs m (b i) x.1 x.2 - (A i).quadraticScore Xs x))
      (inProbability P) (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop ∨
        (∀ᵐ z ∂μ, meanLoss A b c z = meanLoss A b c 0) := by
  rw [← h.pilot_iff hiid hm hp]
  have he := tendsto_finsetSum Finset.univ fun i _ =>
    ((A i).five_expansion hiid m (b i) (ht i)).const_mul (c i)
  simp only [mul_zero, Finset.sum_const_zero, mul_sub, Finset.sum_sub_distrib] at he
  simp only [pilotError, mul_sub, Finset.sum_sub_distrib]
  constructor
  · intro hu
    simpa only [sub_sub_cancel, sub_zero] using hu.sub he
  intro hu
  simpa only [sub_add_cancel, zero_add] using he.add hu

end ChartLaw

/-- Only two ordinary, fixed-temperature posterior means are needed
for total reference loss, with no pole data and no reference moments. -/
theorem pilot_consistent (B : Basin q) (hiid : IsIIDSample q Xs P)
    (hm : Tendsto m atTop atTop) (hr : Tendsto (fun n => (m n : ℝ) / n) atTop atTop)
    (hp : 0 < β) :
    Tendsto (fun x : ℕ × Ω => B.pilotReading Xs m β x.1 x.2 - x.1 * B.fit Xs x)
      (inProbability P) (𝓝 0) := by
  obtain ⟨A⟩ := B.has_atlas
  let D : Unit → Basin q := fun _ => B
  let T : ∀ i, (D i).Atlas := fun _ => A
  obtain ⟨_, _, h⟩ := chart_law T hiid
  have he := (h.pilot_iff hiid hm (b := fun _ => β) (fun _ => hp) (fun _ => 1)).mpr (Or.inl hr)
  simpa only [ChartLaw.pilotError, Fintype.sum_unique, D, one_mul] using he

theorem Atlas.five_consistent (A : B.Atlas) (hiid : IsIIDSample q Xs P)
    (hm : Tendsto m atTop atTop) (hr : Tendsto (fun n => (m n : ℝ) / n) atTop atTop)
    (hp : 0 < β) (ht : R.Valid q) :
    Tendsto (fun x : ℕ × Ω => B.fiveReading R Xs m β x.1 x.2 - A.quadraticScore Xs x)
      (inProbability P) (𝓝 0) := by
  simpa only [sub_add_cancel, zero_add] using
    (A.five_expansion hiid m β ht).add (B.pilot_consistent hiid hm hr hp)

end Basin
end Rati.SLT.Phase
