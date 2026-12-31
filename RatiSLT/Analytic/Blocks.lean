/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.WBICLaw
import Mathlib.MeasureTheory.Measure.FiniteMeasureProd

/-!
# Independence of pooled and contrast fields

Take any two growing adjacent blocks of an iid stream. Even if their
relative sizes have no limit, the pooled standardized sum and the
orthogonal contrast converge jointly to independent copies of the
same Gaussian. The application is to the full Wat09 chart field over
any finite family of basins. It permits postprocessing at all powers
on one shared sample, including singular observations of rank zero.

The pilot size is deterministic. Only individual block lengths have
to diverge. All statements use the original probability space.
-/

noncomputable section

namespace Rati.SLT.Phase.Blocks

open MeasureTheory ProbabilityTheory Filter Topology Set Function Real SingularLearningTheory
open Rati.SLT.Phase.Stream

variable {X Ω Ω' : Type*} [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace Ω']
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Q : Measure Ω'} [IsProbabilityMeasure Q] {Xs : ℕ → Ω → X}
  {m : ℕ → ℕ}

/-- Successive samples may use different measure-preserving maps.
The inequality on outer probabilities needs no joint measurability. -/
theorem transfer {T : ℕ → Ω → Ω'} (ht : ∀ n, MeasurePreserving (T n) P Q)
    (hm : Tendsto m atTop atTop) :
    Tendsto (fun x : ℕ × Ω => (m x.1, T x.1 x.2)) (inProbability P) (inProbability Q) := by
  refine tendsto_iff_forall_eventually_mem.mpr fun S hS =>
    eventually_inProbability.mpr fun ε he => ?_
  filter_upwards [hm.eventually (eventually_inProbability.mp hS ε he)] with n hn
  exact (ENNReal.toReal_mono (measure_ne_top _ _)
    ((ht n).measure_preimage_le {ω | (m n, ω) ∉ S})).trans hn

def data (Xs : ℕ → Ω → X) (k : ℕ) (ω : Ω) (i : ℕ) := Xs (k+i) ω

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem preserves (hiid : IsIIDSample q Xs P) (k : ℕ) :
    MeasurePreserving (data Xs k) P (law q) :=
  preserving (Xs := fun i => Xs (k+i)) ⟨fun i => hiid.measurePreserving (k+i),
    hiid.indep.precomp (show Injective (k + ·) from fun _ _ h => Nat.add_left_cancel h)⟩

theorem pooled_grows (m : ℕ → ℕ) : Tendsto (fun n => n + m n) atTop atTop :=
  tendsto_atTop_mono (fun n => Nat.le_add_right n _) tendsto_id

theorem slice (hiid : IsIIDSample q Xs P) (k : ℕ → ℕ) (hm : Tendsto m atTop atTop) :
    Tendsto (fun x : ℕ × Ω => (m x.1, data Xs (k x.1) x.2))
      (inProbability P) (inProbability (law q)) :=
  transfer (T := fun n => data Xs (k n)) (P := P) (Q := law q)
    (fun n => preserves hiid (k n)) hm

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E} [IsProbabilityMeasure μ] {W : X → E}

/-- Standardized sum on the block of length n starting at k. -/
def sample (W : X → E) (Xs : ℕ → Ω → X) (k n : ℕ) (ω : Ω) :=
  (√n)⁻¹ • ∑ i ∈ Finset.range n, W (Xs (k+i) ω)

omit [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] in
theorem sample_zero (W : X → E) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    sample W Xs 0 n ω = (√n)⁻¹ • ∑ i ∈ Finset.range n, W (Xs i ω) := by
  simp only [sample, zero_add]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_sample (hiid : IsIIDSample q Xs P) (hw : Measurable W) (k n : ℕ) :
    Measurable (sample W Xs k n) :=
  (Finset.measurable_fun_sum _ fun i _ => hw.comp
    (hiid.measurePreserving (k+i)).measurable).const_smul _

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem independent (hiid : IsIIDSample q Xs P) (hw : Measurable W) (n k : ℕ) :
    IndepFun (sample W Xs 0 n) (sample W Xs n k) P := by
  let I := Finset.range n
  let J := Finset.Ico n (n+k)
  have hd : Disjoint I J := Finset.disjoint_left.mpr fun i hi hj =>
    (Finset.mem_range.mp hi).not_ge (Finset.mem_Ico.mp hj).1
  let F (m : ℕ) (S : Finset ℕ) (x : S → X) := (√m)⁻¹ • ∑ i, W (x i)
  have h (m S) : Measurable (F m S) :=
    (Finset.measurable_fun_sum _ fun i _ => hw.comp (measurable_pi_apply i)).const_smul _
  have he (m S ω) : F m S (fun i => Xs i ω) =
      (√m)⁻¹ • ∑ i ∈ S, W (Xs i ω) :=
    congrArg ((√m)⁻¹ • ·) (Finset.sum_finset_coe (fun i => W (Xs i ω)) S)
  have hh := (hiid.indep.indepFun_finset I J hd
    (fun i => (hiid.measurePreserving i).measurable)).comp (h n I) (h k J)
  simp only [comp_def, he, I, J, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left] at hh
  unfold sample
  simpa only [zero_add] using hh

omit [IsProbabilityMeasure P] in
theorem shift_map (hiid : IsIIDSample q Xs P) (hw : Measurable W) (k n : ℕ) :
    P.map (sample W Xs k n) = P.map (sample W Xs 0 n) := by
  have he (j : ℕ) : P.map (sample W Xs j n) = (law q).map (sample W obs 0 n) := by
    have hu := Measure.map_map (μ := P) (measurable_sample (iid q) hw 0 n)
      (preserves hiid j).measurable
    rw [(preserves hiid j).map_eq] at hu
    have he : sample W obs 0 n ∘ data Xs j = sample W Xs j n := by
      funext x
      simp only [sample, obs, data, comp_def, zero_add]
    rw [he] at hu
    exact hu.symm
  exact (he k).trans (he 0).symm

def pair (W : X → E) (Xs : ℕ → Ω → X) (m : ℕ → ℕ) (n : ℕ) (ω : Ω) :=
  (sample W Xs 0 n ω, sample W Xs n (m n) ω)

theorem pair_limit (hiid : IsIIDSample q Xs P) (hw : Measurable W)
    (hl : TendstoInDistribution (sample W Xs 0) atTop id (fun _ => P) μ)
    (hm : Tendsto m atTop atTop) :
    TendstoInDistribution (pair W Xs m) atTop id (fun _ => P) (μ.prod μ) := by
  refine ⟨fun n => ((measurable_sample hiid hw _ _).prodMk
    (measurable_sample hiid hw _ _)).aemeasurable, aemeasurable_id, ?_⟩
  have ht := ProbabilityMeasure.continuous_prod.continuousAt.tendsto.comp
    (hl.tendsto.prodMk_nhds (hl.tendsto.comp hm))
  refine (tendsto_congr' (.of_forall fun n => ?_)).mp (ht.mono_right ?_)
  · apply Subtype.ext
    change (P.map (sample W Xs 0 n)).prod (P.map (sample W Xs 0 (m n))) =
      P.map (fun ω => (sample W Xs 0 n ω, sample W Xs n (m n) ω))
    rw [(independent hiid hw _ _).map_prod_eq_prod_map_map
      (measurable_sample hiid hw _ _).aemeasurable (measurable_sample hiid hw _ _).aemeasurable,
      shift_map hiid hw n]
  refine le_of_eq (congrArg _ (Subtype.ext ?_))
  exact (show (μ.map id).prod (μ.map id) = (μ.prod μ).map id by simp)

/-! ## Rotations even when the block ratio has no limit -/

omit [NormedSpace ℝ E] [SecondCountableTopology E] in
theorem along {Z : ℕ → Ω → E} {V : Ω' → E}
    (h : TendstoInDistribution Z atTop V (fun _ => P) Q) (hm : Tendsto m atTop atTop) :
    TendstoInDistribution (fun n => Z (m n)) atTop V (fun _ => P) Q :=
  ⟨fun n => h.forall_aemeasurable (m n), h.aemeasurable_limit, h.tendsto.comp hm⟩

omit [NormedSpace ℝ E] in
theorem scalar {Z : ℕ → Ω → E} {V : Ω' → E}
    (h : TendstoInDistribution Z atTop V (fun _ => P) Q)
    {r : ℕ → ℝ} {a : ℝ} (hr : Tendsto r atTop (𝓝 a)) :
    TendstoInDistribution (fun n ω => (Z n ω, r n)) atTop (fun ω => (V ω, a)) (fun _ => P) Q :=
  h.prodMk_of_tendstoInMeasure_const _ _ _
    ((tendsto_inProbability_iff (f := fun x : ℕ × Ω => r x.1)).mp (hr.comp horizon))
    (fun _ => aemeasurable_const)

def other (r : ℝ) := √(1 - r ^ 2)

def rotate (r : ℝ) (z : E × E) :=
  (r • z.1 + other r • z.2, -(other r) • z.1 + r • z.2)

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem continuous_rotate : Continuous (fun x : (E × E) × ℝ => rotate x.2 x.1) := by
  unfold rotate other
  fun_prop

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] in
theorem continuous_at_ratio (r : ℝ) : Continuous (rotate (E := E) r) :=
  continuous_rotate.comp (continuous_id.prodMk continuous_const)

variable [CompleteSpace E]

omit [IsProbabilityMeasure q] [IsProbabilityMeasure μ] in
theorem rotate_map (h : Rotation.Matching q W μ) {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    (μ.prod μ).map (rotate r) = μ.prod μ := by
  have hg := h.gaussian
  have he : rotate (E := E) r = ContinuousLinearMap.rotation (arccos r) := by
    ext z <;> simp only [rotate, ContinuousLinearMap.rotation_apply, other, sin_arccos,
      cos_arccos (le_trans (by norm_num) hr.1) hr.2]
  rw [he, IsGaussian.map_rotation_eq_self_of_forall_strongDual_eq_zero h.centered]

omit [IsProbabilityMeasure q] in
theorem rotate_limit (h : Rotation.Matching q W μ)
    {Z : ℕ → Ω → E × E} (hz : TendstoInDistribution Z atTop id (fun _ => P) (μ.prod μ))
    {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Icc (0 : ℝ) 1) :
    TendstoInDistribution (fun n ω => rotate (r n) (Z n ω)) atTop id (fun _ => P) (μ.prod μ) := by
  refine ⟨fun n => (continuous_at_ratio _).measurable.comp_aemeasurable
    (hz.forall_aemeasurable n), aemeasurable_id, ?_⟩
  refine tendsto_iff_forall_eventually_mem.mpr fun S hS => ?_
  by_contra hn
  obtain ⟨φ, hφ, hw⟩ := extraction_of_frequently_atTop (not_eventually.mp hn)
  obtain ⟨a, ha, ψ, hψ, ht⟩ := isCompact_Icc.tendsto_subseq
    (x := fun n => r (φ n)) (fun n => hr _)
  let k := φ ∘ ψ
  have hl := (scalar (along hz (hφ.tendsto_atTop.comp hψ.tendsto_atTop)) ht).continuous_comp
    continuous_rotate
  have he : (μ.prod μ).map (rotate a) = (μ.prod μ).map id :=
    (rotate_map h ha).trans Measure.map_id.symm
  have hu : TendstoInDistribution (fun n ω => rotate (r (k n)) (Z (k n) ω)) atTop id
      (fun _ => P) (μ.prod μ) :=
    ⟨hl.forall_aemeasurable, aemeasurable_id, hl.tendsto.mono_right
      (le_of_eq (congrArg (@nhds (ProbabilityMeasure (E × E)) _) (Subtype.ext he)))⟩
  obtain ⟨n, hn⟩ := (hu.tendsto.eventually hS).exists
  exact hw (ψ n) hn

/-! ## Normalization of two adjacent samples -/

/-- Coefficient of the original sample in the pooled sum. -/
def share (n m : ℕ) := √n / √(n + m : ℝ)

theorem share_mem (n m : ℕ) : share n m ∈ Icc (0 : ℝ) 1 := by
  unfold share
  exact ⟨by positivity, div_le_one_of_le₀ (sqrt_le_sqrt (le_add_of_nonneg_right
    (Nat.cast_nonneg _))) (sqrt_nonneg _)⟩

theorem share_sq {n m : ℕ} (h : 0 < n + m) :
    share n m ^ 2 + share m n ^ 2 = 1 := by
  have hs : (0:ℝ) < n + m := by exact_mod_cast h
  simp only [share, div_pow, sq_sqrt (by positivity : (0:ℝ) ≤ n + m),
    sq_sqrt (Nat.cast_nonneg _), add_comm (m:ℝ) (n:ℝ), ← add_div, div_self hs.ne']

theorem other_sq {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : r ^ 2 + other r ^ 2 = 1 := by
  have he : r ^ 2 ≤ 1 := pow_le_one₀ hr.1 hr.2
  rw [other, sq_sqrt (sub_nonneg.mpr he), add_sub_cancel]

theorem other_share {n m : ℕ} (h : 0 < n + m) : other (share n m) = share m n := by
  rw [other, ← eq_sub_of_add_eq' (share_sq h), sqrt_sq (share_mem m n).1]

theorem large_iff :
    Tendsto (fun n => share n (m n)) atTop (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop := by
  have he : (fun n => share n (m n) ^ 2) =ᶠ[atTop] fun n => (1 + (m n : ℝ) / n)⁻¹ := by
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [share, div_pow, sq_sqrt (by positivity), sq_sqrt (by positivity),
      ← div_self (by positivity : (n:ℝ) ≠ 0), ← add_div, inv_div]
  constructor
  · intro h
    have ht := (h.pow 2).congr' he
    rw [zero_pow (by decide : 2 ≠ 0)] at ht
    have hh : Tendsto (fun n => (1 + (m n : ℝ) / n)⁻¹) atTop (𝓝[>] 0) :=
      tendsto_nhdsWithin_iff.mpr ⟨ht, .of_forall fun n => by
        rw [mem_Ioi]; positivity⟩
    have hu := tendsto_atTop_add_const_left _ (-1) (tendsto_inv_nhdsGT_zero.comp hh)
    simpa only [comp_def, inv_inv, neg_add_cancel_left] using hu
  intro h
  have ht := ((tendsto_atTop_add_const_left _ 1 h).inv_tendsto_atTop.congr' he.symm).sqrt
  simpa only [sqrt_sq (share_mem _ _).1, sqrt_zero] using ht

omit [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] in
theorem pooled_eq (W : X → E) (Xs : ℕ → Ω → X) (n m : ℕ) (ω : Ω) :
    sample W Xs 0 (n+m) ω =
      share n m • sample W Xs 0 n ω + share m n • sample W Xs n m ω := by
  rcases eq_or_ne n 0 with rfl|hn
  · rcases eq_or_ne m 0 with rfl|hm
    · simp [share, sample]
    have hp : 0 < m := Nat.pos_of_ne_zero hm
    simp [share, div_self (by positivity : √(m:ℝ) ≠ 0)]
  rcases eq_or_ne m 0 with rfl|hm
  · have hp := Nat.pos_of_ne_zero hn
    simp [share, div_self (by positivity : √(n:ℝ) ≠ 0)]
  have hp := Nat.pos_of_ne_zero hn
  have hp' := Nat.pos_of_ne_zero hm
  have hc {a b : ℕ} (ha : 0 < a) : share a b * (√a)⁻¹ = (√(a+b:ℝ))⁻¹ := by
    rw [share]; field_simp
  rw [sample_zero, Finset.sum_range_add, smul_add, sample_zero, sample, smul_smul, smul_smul,
    hc hp, hc hp', Nat.cast_add, add_comm (m:ℝ) (n:ℝ)]

/-- The orthogonal fluctuation. Its sign is chosen to give a proper rotation. -/
def residual (n m : ℕ) (x y : E) := -share m n • x + share n m • y

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem pythagoras (L : E →L[ℝ] E →L[ℝ] ℝ) (x y : E) {n m : ℕ} (hn : 0 < n + m) :
    let z := share n m • x + share m n • y
    L x x + L y y - L z z = L (residual n m x y) (residual n m x y) := by
  simp only [residual, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  linear_combination -(L x x + L y y) * share_sq hn

/-- The contrast and the full field converge jointly to independent
Gaussian copies. No limiting sampling fraction is required. -/
theorem joint (hiid : IsIIDSample q Xs P) (h : Rotation.Matching q W μ)
    (hl : TendstoInDistribution (sample W Xs 0) atTop id (fun _ => P) μ)
    (hm : Tendsto m atTop atTop) :
    TendstoInDistribution (fun n ω => (sample W Xs 0 (n + m n) ω,
      residual n (m n) (sample W Xs 0 n ω) (sample W Xs n (m n) ω)))
      atTop id (fun _ => P) (μ.prod μ) := by
  have hu := rotate_limit h (pair_limit hiid h.measurable hl hm) (fun n => share_mem n (m n))
  refine hu.congr (fun n => .of_forall fun ω => ?_) .rfl
  rcases eq_or_ne (n + m n) 0 with he|he
  · have hn : n = 0 := by omega
    have hm : m n = 0 := by omega
    simp [pair, rotate, residual, sample, hn, show m 0 = 0 by rwa [hn] at hm]
  simp only [pair, rotate, other_share (Nat.pos_of_ne_zero he), residual, pooled_eq W Xs n (m n)]

/-- Convergence to a deterministic output of a weak limit.
The variables may take values in different probability spaces. -/
theorem deterministic {V : Type*} [NormedAddCommGroup V] [MeasurableSpace V] [BorelSpace V]
    [SecondCountableTopology V]
    {Z : ℕ → Ω → V} {U : Ω' → V}
    (h : TendstoInDistribution Z atTop U (fun _ => P) Q) (a : V) :
    Tendsto (fun x : ℕ × Ω => Z x.1 x.2) (inProbability P) (𝓝 a) ↔
      ∀ᵐ z ∂Q, U z = a := by
  constructor
  · intro hh
    have he := tendstoInDistribution_unique _ h ((tendsto_inProbability_iff.mp hh
      ).tendstoInDistribution_of_aemeasurable h.forall_aemeasurable aemeasurable_const)
    rw [Measure.map_const, measure_univ, one_smul] at he
    have hz : Q.map U {a}ᶜ = 0 := by simp [he]
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit
      (measurableSet_singleton _).compl] at hz
    exact ae_iff.mpr hz
  intro hh
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_inProbability.mpr fun δ hd => ?_
  let S := {v : V | ε ≤ dist v a}
  have hs : IsClosed S := isClosed_le continuous_const (continuous_id.dist continuous_const)
  have ht := ProbabilityMeasure.limsup_measure_closed_le_of_tendsto h.tendsto hs
  have hv : Q.map U S = 0 := by
    rw [Measure.map_apply_of_aemeasurable h.aemeasurable_limit hs.measurableSet]
    have hz : ∀ᵐ ω ∂Q, dist (U ω) a < ε :=
      hh.mono fun ω hω => by simpa only [hω, dist_self] using he
    simpa only [S, preimage, mem_ofPred_eq, not_lt] using ae_iff.mp hz
  have hun := ht.trans_lt (show Q.map U S < ENNReal.ofReal δ by
    rw [hv]; exact ENNReal.ofReal_pos.mpr hd)
  filter_upwards [eventually_lt_of_limsup_lt hun] with n hn
  change P.map (Z n) S < ENNReal.ofReal δ at hn
  rw [Measure.map_apply_of_aemeasurable (h.forall_aemeasurable n) hs.measurableSet] at hn
  simp only [not_lt]
  exact ENNReal.toReal_le_of_le_ofReal hd.le hn.le

/-- A bounded deterministic modulation can erase a weak limit in
probability only by going to zero, unless the limit is already zero. -/
theorem modulate {Z : ℕ → Ω → ℝ} {V : Ω' → ℝ}
    (hz : TendstoInDistribution Z atTop V (fun _ => P) Q)
    {r : ℕ → ℝ} (hr : ∀ n, r n ∈ Icc (0 : ℝ) 1) :
    Tendsto (fun x : ℕ × Ω => r x.1 * Z x.1 x.2) (inProbability P) (𝓝 0) ↔
      Tendsto r atTop (𝓝 0) ∨ ∀ᵐ z ∂Q, V z = 0 := by
  have hc : Continuous (fun p : ℝ × ℝ => p.2 * p.1) := by fun_prop
  constructor
  · intro ht
    by_cases h : Tendsto r atTop (𝓝 0)
    · exact Or.inl h
    right
    rw [Metric.tendsto_nhds] at h
    push Not at h
    obtain ⟨ε, he, hε⟩ := h
    obtain ⟨φ, hφ, hh⟩ := extraction_of_frequently_atTop hε
    obtain ⟨a, _, ψ, hψ, ha⟩ := isCompact_Icc.tendsto_subseq (x := r ∘ φ)
      (fun n => hr _)
    have hp : 0 < a := he.trans_le (ge_of_tendsto ha (.of_forall fun n => by
      simpa only [comp_apply, Real.dist_eq, sub_zero, abs_of_nonneg (hr _).1] using hh (ψ n)))
    have hh' := (scalar (along hz (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
      ha).continuous_comp hc
    have hh'' := ht.comp (transfer (T := fun _ => id) (P := P) (Q := P)
      (fun _ => MeasurePreserving.id _) (hφ.tendsto_atTop.comp hψ.tendsto_atTop))
    exact ((deterministic hh' 0).mp hh'').mono fun ω hw =>
      (mul_eq_zero.mp hw).resolve_left hp.ne'
  rintro (h|h)
  · exact (deterministic ((scalar hz h).continuous_comp hc) 0).mpr
      (.of_forall fun _ => zero_mul _)
  have ht := (deterministic hz 0).mpr h
  exact squeeze_zero_norm (a := fun x : ℕ × Ω => ‖Z x.1 x.2‖) (fun x => by
    rw [norm_mul, Real.norm_eq_abs (r _), abs_of_nonneg (hr _).1]
    exact mul_le_of_le_one_left (norm_nonneg _) (hr _).2) (by simpa using ht.norm)

/-! ## Exact scale of the quadratic error -/

/-- Half the rotation angle diagonalizes the difference between the
pilot and pooled quadratic statistics. -/
def half (r : ℝ) := √((1+r)/2)

theorem half_mem {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : half r ∈ Icc (0 : ℝ) 1 :=
  ⟨sqrt_nonneg _, sqrt_le_one.mpr (by linarith [hr.2])⟩

theorem half_square {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) : half r ^ 2 = (1+r)/2 :=
  sq_sqrt (by linarith [hr.1])

theorem half_double {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    2 * half r * other (half r) = other r := by
  have he : other (half r) ^ 2 = (1-r)/2 := by
    linarith only [other_sq (half_mem hr), half_square hr]
  have hh : (2 * half r * other (half r)) ^ 2 = other r ^ 2 := by
    rw [mul_pow, mul_pow, half_square hr, he]
    nlinarith only [other_sq hr]
  exact (sq_eq_sq₀ (mul_nonneg (mul_nonneg zero_le_two (half_mem hr).1)
    (sqrt_nonneg _)) (sqrt_nonneg _)).mp hh

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem difference (L : E →L[ℝ] E →L[ℝ] ℝ) (x y : E)
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1) :
    let z := (rotate r (x, y)).1
    let p := rotate (half r) (x, y)
    L y y - L z z = r * (L p.2 p.2 - L p.1 p.1) := by
  simp only [rotate, map_add, map_smul, _root_.add_apply, _root_.smul_apply, smul_eq_mul]
  linear_combination
    -(L y y) * other_sq hr +
      (r * (L y y - L x x)) * other_sq (half_mem hr) +
      (2 * r * (L x x - L y y)) * half_square hr +
      (r * (L x y + L y x)) * half_double hr

def quadratic (L : E →L[ℝ] E →L[ℝ] ℝ) (z : E) := L z z

def gap (L : E →L[ℝ] E →L[ℝ] ℝ) (z : E × E) := quadratic L z.2 - quadratic L z.1

omit [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E] in
theorem gap_continuous (L : E →L[ℝ] E →L[ℝ] ℝ) : Continuous (gap L) := by
  have hc : Continuous (quadratic L) := L.continuous₂.comp (continuous_id.prodMk continuous_id)
  exact (hc.comp continuous_snd).sub (hc.comp continuous_fst)

theorem gap_zero_iff (h : Rotation.Matching q W μ) (L : E →L[ℝ] E →L[ℝ] ℝ) :
    (∀ᵐ z ∂μ.prod μ, gap L z = 0) ↔ ∀ᵐ z ∂μ, L z z = 0 := by
  constructor
  · intro he
    have h₀ : (0 : E) ∈ μ.support :=
      (h.support_iff _).mpr fun l _ => l.map_zero
    have hc : Continuous (quadratic L) := L.continuous₂.comp (continuous_id.prodMk continuous_id)
    filter_upwards [Measure.ae_ae_of_ae_prod he] with x hx
    have ha : quadratic L 0 - quadratic L x = 0 :=
      Measure.support_subset_of_isClosed (t := {y | quadratic L y - quadratic L x = 0})
        (isClosed_eq (hc.sub continuous_const) continuous_const) hx h₀
    simpa only [quadratic, map_zero, _root_.zero_apply, zero_sub, neg_eq_zero]
      using ha
  intro he
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae he,
    Measure.quasiMeasurePreserving_snd.ae he] with z ha hb
  exact sub_eq_zero.mpr (hb.trans ha.symm)

/-- Error of using one pilot to isolate the extensive loss.
The reference loss cancels, leaving a difference of quadratic forms. -/
def error (L : E →L[ℝ] E →L[ℝ] ℝ) (W : X → E) (Xs : ℕ → Ω → X) (m : ℕ → ℕ)
    (n : ℕ) (ω : Ω) :=
  quadratic L (sample W Xs n (m n) ω) - quadratic L (sample W Xs 0 (n + m n) ω)

def scaled (L : E →L[ℝ] E →L[ℝ] ℝ) (W : X → E) (Xs : ℕ → Ω → X) (m : ℕ → ℕ)
    (n : ℕ) (ω : Ω) :=
  gap L (rotate (half (share n (m n))) (pair W Xs m n ω))

omit [MeasurableSpace X] [MeasurableSpace Ω] [MeasurableSpace E] [BorelSpace E]
  [SecondCountableTopology E] [CompleteSpace E] in
theorem error_eq (L : E →L[ℝ] E →L[ℝ] ℝ) (W : X → E) (Xs : ℕ → Ω → X) (m : ℕ → ℕ)
    {n : ℕ} (hn : 0 < n) (ω : Ω) :
    error L W Xs m n ω = share n (m n) * scaled L W Xs m n ω := by
  have he := difference L (sample W Xs 0 n ω) (sample W Xs n (m n) ω)
    (share_mem n (m n))
  simp only [error, scaled, gap, quadratic, pair, pooled_eq W Xs n (m n)]
  simpa only [rotate, other_share (show 0 < n + m n by omega)] using he

theorem scaled_law (hiid : IsIIDSample q Xs P) (h : Rotation.Matching q W μ)
    (hl : TendstoInDistribution (sample W Xs 0) atTop id (fun _ => P) μ)
    (hm : Tendsto m atTop atTop) (L : E →L[ℝ] E →L[ℝ] ℝ) :
    TendstoInDistribution (scaled L W Xs m) atTop (gap L) (fun _ => P) (μ.prod μ) :=
  (rotate_limit h (pair_limit hiid h.measurable hl hm)
    (fun n => half_mem (share_mem n (m n)))).continuous_comp (gap_continuous L)

/-- Exact criterion for vanishing pilot error. The exceptional case
is intrinsic to the restriction of the quadratic form to the
Gaussian support. This covers signed contrasts of multiple basins. -/
theorem consistent_iff (hiid : IsIIDSample q Xs P) (h : Rotation.Matching q W μ)
    (hl : TendstoInDistribution (sample W Xs 0) atTop id (fun _ => P) μ)
    (hm : Tendsto m atTop atTop) (L : E →L[ℝ] E →L[ℝ] ℝ) :
    Tendsto (fun x : ℕ × Ω => error L W Xs m x.1 x.2) (inProbability P) (𝓝 0) ↔
      Tendsto (fun n => (m n : ℝ) / n) atTop atTop ∨ ∀ᵐ z ∂μ, L z z = 0 := by
  have ht := modulate (scaled_law hiid h hl hm L) (fun n => share_mem n (m n))
  rw [gap_zero_iff h, large_iff] at ht
  refine Iff.trans (tendsto_congr' ?_) ht
  filter_upwards [horizon.eventually (eventually_gt_atTop 0)] with x hx
  exact error_eq L W Xs m hx x.2

end Rati.SLT.Phase.Blocks
