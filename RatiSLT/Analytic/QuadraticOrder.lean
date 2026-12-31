/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.WBICLaw

/-!
# Direction of the quadratic shift in a singular competition

Which side of a predicted switch is actually reached first? For a
comparison of any number of WBIC corrections, the law is either zero
or absolutely continuous. It is one-sided exactly under a semidefinite
order on the intrinsic pair kernels. Otherwise every interval in the
real line is charged. The test uses the original observation space.

We also give the joint test for arbitrary strict rankings. Pairwise
feasibility alone does not give simultaneous feasibility.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology MeasureTheory ProbabilityTheory Set Real SingularLearningTheory Function

variable {Ω X I : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {q : Measure X} {P : Measure Ω} {Xs : ℕ → Ω → X}

/-- A positive semidefinite kernel after removing one null observation set.
Repeated observations and arbitrary signed real weights are allowed. -/
def PairKernel.Positive (K : PairKernel q) : Prop :=
  ∃ V ∈ ae q, ∀ (n : ℕ) (x : Fin n → X), (∀ j, x j ∈ V) →
    ∀ w : Fin n → ℝ, 0 ≤ ∑ i, ∑ j, w i * (w j * K.val (x i) (x j))

namespace Rotation
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem analytic_arc (x y : E) (t : ℝ) : AnalyticAt ℝ (arc x y) t :=
  (Real.analyticAt_cos.smul (analyticAt_const (v := x))).add
    (Real.analyticAt_sin.smul (analyticAt_const (v := y)))

theorem bilinear (L : E →L[ℝ] E →L[ℝ] ℝ) : AlongArcs (fun z => L z z) :=
  fun x y t _ => (L.analyticAt_bilinear _).comp
    ((analytic_arc x y t).prod (analytic_arc x y t))

variable [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
  {μ : Measure E}

/-- Scaling in the Gaussian support turns a single strict sign into
essentially unbounded realizations with the same sign. -/
theorem ray {W : X → E} [IsProbabilityMeasure q] [CompleteSpace E]
    (h : Matching q W μ) (L : E →L[ℝ] E →L[ℝ] ℝ)
    {z : E} (hz : z ∈ μ.support) (hp : 0 < L z z) (b : ℝ) :
    μ {x | b ≤ L x x} ≠ 0 := by
  let t := √((|b|+1)/L z z)
  have he : b < L (t • z) (t • z) := by
    rw [L.map_smul, smul_apply, map_smul, smul_eq_mul,
      smul_eq_mul, ← mul_assoc, ← sq, show t^2 = (|b|+1)/L z z from sq_sqrt (by positivity),
      div_mul_cancel₀ _ hp.ne']
    exact (le_abs_self b).trans_lt (lt_add_one _)
  have hc : Continuous (fun x => L x x) := L.continuous₂.comp (continuous_id.prodMk continuous_id)
  exact ((Measure.mem_support_iff_forall _).mp (h.smul hz t) _
    (hc.continuousAt (Ici_mem_nhds he))).ne'

end Rotation

namespace Basin.ChartLaw

variable [Fintype I] [IsProbabilityMeasure q] {D : I → Basin q} (A : ∀ i, (D i).Atlas)

def coordinate (i : I) : ChartSpace A →L[ℝ] ChartSpace A →L[ℝ] ℝ :=
  (A i).covarianceForm.bilinearComp (ContinuousLinearMap.proj i) (ContinuousLinearMap.proj i)

/-- A signed combination of the WBIC corrections. -/
def weighted (c : I → ℝ) : ChartSpace A →L[ℝ] ChartSpace A →L[ℝ] ℝ :=
  ∑ i, c i • coordinate A i

theorem coordinate_self (i : I) (z : ChartSpace A) :
    coordinate A i z z = (A i).varianceForm (z i) := (A i).covarianceForm_self _

theorem weighted_eq (c : I → ℝ) (z y : ChartSpace A) :
    weighted A c z y = ∑ i, c i * (A i).covarianceForm (z i) (y i) := by
  simp only [weighted, sum_apply, smul_apply]
  rfl

theorem weighted_symm (c : I → ℝ) (z y : ChartSpace A) :
    weighted A c z y = weighted A c y z := by
  rw [weighted_eq, weighted_eq]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [(A i).covarianceForm_symm]

theorem weighted_score (c : I → ℝ) (z : ChartSpace A) :
    weighted A c z z = ∑ i, c i * (A i).varianceForm (z i) := by
  simp only [weighted_eq, Atlas.covarianceForm_self]

def kernel (L : ChartSpace A →L[ℝ] ChartSpace A →L[ℝ] ℝ)
    (s : ∀ z y, L z y = L y z) : PairKernel q :=
  .ofBilinear L s (innovations_measurable A) (innovations_second A) (innovations_center A)

theorem weighted_kernel (c : I → ℝ) (x y : X) :
    (kernel A (weighted A c) (weighted_symm A c)).val x y =
      ∑ i, c i * (A i).pair.val x y :=
  weighted_eq A c (innovations A x) (innovations A y)

variable {A} [IsProbabilityMeasure P] {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
  (L : ChartSpace A →L[ℝ] ChartSpace A →L[ℝ] ℝ) (s : ∀ z y, L z y = L y z)

theorem quadratic_continuous {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    (M : V →L[ℝ] V →L[ℝ] ℝ) : Continuous (fun z => M z z) :=
  M.continuous₂.comp (continuous_id.prodMk continuous_id)

theorem polarization (n : ℕ) (x : Fin n → X) (w : Fin n → ℝ) :
    L (∑ j, w j • innovations A (x j)) (∑ j, w j • innovations A (x j)) =
      ∑ i, ∑ j, w i * (w j * (kernel A L s).val (x i) (x j)) := by
  simp only [map_sum L, sum_apply, map_smul,
    smul_apply, map_sum, smul_eq_mul, Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [s]
    rfl

include h hiid

theorem positive_iff :
    (∀ᵐ z ∂μ, 0 ≤ L z z) ↔ (kernel A L s).Positive := by
  simpa only [PairKernel.Positive, mem_ofPred_eq, polarization L s] using
    h.closed_iff hiid (S := {z | 0 ≤ L z z})
      (isClosed_le continuous_const (quadratic_continuous L))

theorem zero_iff :
    (∀ᵐ z ∂μ, L z z = 0) ↔ uncurry (kernel A L s).val =ᵐ[q.prod q] 0 := by
  have hc : IsClosed {z | L z z = 0} := isClosed_eq (quadratic_continuous L) continuous_const
  constructor
  · intro he
    have hz : ∀ z ∈ μ.support, L z z = 0 :=
      fun _ hz => Measure.support_subset_of_isClosed hc he hz
    filter_upwards [Measure.quasiMeasurePreserving_fst.ae h.matching.feature,
      Measure.quasiMeasurePreserving_snd.ae h.matching.feature] with p hx hy
    let x := innovations A p.1
    let y := innovations A p.2
    have ha : x + y ∈ μ.support := by
      refine (h.matching.support_iff _).mpr fun l hl => ?_
      rw [map_add, (h.matching.support_iff x).mp hx l hl, (h.matching.support_iff y).mp hy l hl,
        add_zero]
    have he := hz _ ha
    rw [L.map_add, add_apply, map_add, map_add, s y x, hz x hx, hz y hy] at he
    change L x y = 0
    linarith
  · intro he
    have hf : (kernel A L s).Factors (innovations A) :=
      fun x => ⟨_, (L (innovations A x)).continuous, fun _ => rfl⟩
    obtain ⟨V, hv, hz⟩ := (kernel A L s).square (innovations_measurable A) hf he
    refine (h.closed_iff hiid hc).mpr ⟨V, hv, fun n x hx w => ?_⟩
    change L _ _ = 0
    rw [polarization L s]
    exact Finset.sum_eq_zero fun i _ => Finset.sum_eq_zero fun j _ => by
      rw [hz _ (hx i) _ (hx j), mul_zero, mul_zero]

/-- An intrinsic dichotomy, including the case of an infinite rank fluctuation. -/
theorem density_iff_kernel :
    μ.map (fun z => L z z) ≪ volume ↔ ¬ uncurry (kernel A L s).val =ᵐ[q.prod q] 0 := by
  rw [h.density_iff (quadratic_continuous L) (Rotation.bilinear L), ← h.zero_iff hiid L s]
  simp only [map_zero]
  constructor
  · rintro ⟨z, hz, hne⟩ he
    exact hne (Measure.support_subset_of_isClosed (t := {x | L x x = 0})
      (isClosed_eq (quadratic_continuous L) continuous_const) he hz)
  intro he
  by_contra! hn
  exact he (Eventually.mono Measure.support_mem_ae hn)

/-- If the kernel fails the semidefinite test, the negative tail
is unbounded and every bounded interval on that side is charged. -/
theorem left_tail_iff :
    (∀ b : ℝ, μ {z | L z z ≤ b} ≠ 0) ↔ ¬ (kernel A L s).Positive := by
  rw [← h.positive_iff hiid L s]
  constructor
  · intro h' he
    obtain ⟨z, hz, hz'⟩ := ((frequently_ae_mem_iff.mpr (h' (-1))).and_eventually he).exists
    exact (show (0:ℝ) ≤ -1 from hz'.trans hz).not_gt (by norm_num)
  intro he b
  obtain ⟨z, hz, hl⟩ : ∃ z ∈ μ.support, L z z < 0 := by
    by_contra! hn
    exact he (Eventually.mono Measure.support_mem_ae hn)
  have hr := Rotation.ray h.matching (-L) hz (by simpa using hl) (-b)
  simpa using hr

omit hiid in
/-- A small or zero correction is always in the support, even
when all nonzero corrections have the same sign. -/
theorem small (ε : ℝ) (hp : 0 < ε) : μ {z | |L z z| < ε} ≠ 0 := by
  have hz : (0 : ChartSpace A) ∈ μ.support :=
    (h.matching.support_iff _).mpr fun l _ => map_zero l
  have hc := (quadratic_continuous L).abs
  exact ((Measure.mem_support_iff_forall _).mp hz _
    (hc.continuousAt (Iio_mem_nhds (by simpa using hp)))).ne'

theorem right_tail_iff :
    (∀ b : ℝ, μ {z | b ≤ L z z} ≠ 0) ↔
      ¬ (kernel A (-L) (fun x y => congrArg Neg.neg (s x y))).Positive := by
  rw [← h.left_tail_iff hiid (-L) (fun x y => congrArg Neg.neg (s x y))]
  exact ⟨fun h' b => by simpa only [neg_apply, neg_le, neg_neg] using h' (-b),
    fun h' b => by simpa only [neg_apply, neg_le, neg_neg] using h' (-b)⟩

/-- Two-sided variation implies equivalence to Lebesgue measure on
every compact interval, including ones far from zero. -/
theorem two_sided (hn : ¬ (kernel A L s).Positive)
    (hp : ¬ (kernel A (-L) (fun x y => congrArg Neg.neg (s x y))).Positive)
    (a b : ℝ) : volume.restrict (Icc a b) ≪ μ.map (fun z => L z z) :=
  h.matching.invariant.interval (quadratic_continuous L).measurable (Rotation.bilinear L)
    ((h.left_tail_iff hiid L s).mpr hn a) ((h.right_tail_iff hiid L s).mpr hp b)

/-- A deterministic translation is harmless unless both the
translation and the kernel vanish. -/
theorem no_tie (a : ℝ) (hne : a ≠ 0 ∨ ¬ uncurry (kernel A L s).val =ᵐ[q.prod q] 0) :
    ∀ᵐ z ∂μ, L z z ≠ a := by
  by_cases he : uncurry (kernel A L s).val =ᵐ[q.prod q] 0
  · filter_upwards [(h.zero_iff hiid L s).mpr he] with z hz
    exact hz ▸ (hne.resolve_right (not_not.mpr he)).symm
  have hd := (h.density_iff_kernel hiid L s).mpr he (measure_singleton a)
  rw [Measure.map_apply (quadratic_continuous L).measurable (measurableSet_singleton a)] at hd
  simpa [ae_iff, Set.preimage] using hd

end Basin.ChartLaw

namespace Basin.ChartLaw
variable [Fintype I] [IsProbabilityMeasure q] [IsProbabilityMeasure P] {D : I → Basin q}
  {A : ∀ i, (D i).Atlas} {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  {J : Type*} [Finite J] (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
  (L : J → ChartSpace A →L[ℝ] ChartSpace A →L[ℝ] ℝ) (s : ∀ j z y, L j z y = L j y z)
  (a : J → ℝ)

/-- Test on the observation space for the possibility of a list
of simultaneous strict inequalities. The same weights and inputs
must satisfy all the inequalities. -/
def Feasible : Prop :=
  ∀ V ∈ ae q, ∃ (n : ℕ) (x : Fin n → X), (∀ k, x k ∈ V) ∧ ∃ w : Fin n → ℝ,
    ∀ j, a j < ∑ i, ∑ k, w i * (w k * (kernel A (L j) (s j)).val (x i) (x k))

include h hiid

theorem feasible_iff :
    μ {z | ∀ j, a j < L j z z} ≠ 0 ↔ Feasible L s a := by
  let U := {z | ∀ j, a j < L j z z}
  have ho : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (quadratic_continuous _)
  have hh := h.closed_iff hiid ho.isClosed_compl
  rw [ae_iff] at hh
  simp only [mem_compl_iff, not_not, ofPred_mem_eq] at hh
  change (μ U = 0) ↔ _ at hh
  rw [ne_eq, hh]
  simp only [U, mem_ofPred_eq, Feasible, fun j => polarization (L j) (s j)]
  push Not
  rfl

theorem strict_probability {Y : ℕ → Ω → J → ℝ}
    (hm : ∀ n, AEMeasurable (Y n) P)
    (he : ∀ j, Tendsto (fun x =>
        Y x.1 x.2 j - L j (fields A Xs x.1 x.2) (fields A Xs x.1 x.2))
      (inProbability P) (𝓝 0))
    (hne : ∀ j, a j ≠ 0 ∨ ¬ uncurry (kernel A (L j) (s j)).val =ᵐ[q.prod q] 0) :
    Tendsto (fun n => P.real {ω | ∀ j, a j < Y n ω j}) atTop
      (𝓝 (μ.real {z | ∀ j, a j < L j z z})) := by
  let := Fintype.ofFinite J
  let g (z : ChartSpace A) (j : J) := L j z z
  have hc : Continuous g := continuous_pi fun _ => quadratic_continuous _
  have ht : TendstoInDistribution Y atTop g (fun _ => P) μ :=
    tendstoInDistribution_of_tendstoInMeasure_sub _ _ (h.limit.continuous_comp hc)
      ((tendsto_inProbability_iff
        (f := fun x => Y x.1 x.2 - g (fields A Xs x.1 x.2)) (a := 0)).mp
        (tendsto_pi_nhds.mpr he)) hm
  let U := {y : J → ℝ | ∀ j, a j < y j}
  have ho : IsOpen U := by
    simp only [U, ofPred_forall]
    exact isOpen_iInter_of_finite fun j => isOpen_lt continuous_const (continuous_apply j)
  have hz : μ.map g (frontier U) = 0 := by
    rw [Measure.map_apply hc.measurable isClosed_frontier.measurableSet]
    suffices ∀ᵐ z ∂μ, g z ∉ frontier U by simpa [ae_iff, Set.preimage] using this
    filter_upwards [ae_all_iff.mpr fun j => h.no_tie hiid (L j) (s j) (a j) (hne j)] with z hz
    rw [frontier, ho.interior_eq]
    intro hx
    apply hx.2
    intro j
    have hl : closure U ⊆ {y | a j ≤ y j} := closure_minimal
      (fun _ hy => (hy j).le) (isClosed_le continuous_const (continuous_apply j))
    exact lt_of_le_of_ne (hl hx.1) (hz j).symm
  have hu := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' ht.tendsto hz
  change Tendsto (fun n => P.map (Y n) U) atTop (𝓝 (μ.map g U)) at hu
  rw [Measure.map_apply hc.measurable ho.measurableSet] at hu
  refine ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hu).congr fun n => ?_
  rw [Function.comp_apply, Measure.map_apply_of_aemeasurable (hm n) ho.measurableSet]
  rfl

end Basin.ChartLaw

namespace Basin

variable [IsProbabilityMeasure q] [IsProbabilityMeasure P]
  [Fintype I] {D : I → Basin q} {A : ∀ i, (D i).Atlas}
  {μ : Measure (ChartSpace A)} [IsProbabilityMeasure μ]
  {b : ℕ × Ω → ℝ} {v : ℕ × Ω → I → ℝ}

/-- Observed pairwise log odds per unit of inverse temperature.
The additive charge v is minus the log prior weight. -/
def scaledOdds [Nonempty I] (D : I → Basin q) (i j : I) (Xs : ℕ → Ω → X)
    (b : ℕ × Ω → ℝ) (v : ℕ × Ω → I → ℝ) (x : ℕ × Ω) :=
  let p := posterior (energies D (b x) Xs x + v x)
  log (p i / p j) / b x

/-- The same statistic on the fitted diagram. -/
def fittedOdds (D : I → Basin q) (i j : I) (Xs : ℕ → Ω → X)
    (b : ℕ × Ω → ℝ) (v : ℕ × Ω → I → ℝ) (x : ℕ × Ω) :=
  ((D j).fitted Xs x (x.1 * b x) + v x j -
    ((D i).fitted Xs x (x.1 * b x) + v x i)) / b x

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
theorem measurable_scaledOdds [Nonempty I] (D : I → Basin q) (i j : I)
    (hiid : IsIIDSample q Xs P) {n : ℕ} (hb : AEMeasurable (fun ω => b (n, ω)) P)
    (hv : ∀ k, AEMeasurable (fun ω => v (n, ω) k) P) :
    AEMeasurable (fun ω => scaledOdds D i j Xs b v (n, ω)) P := by
  have hm (k : I) : AEMeasurable (fun ω => (D k).energy (b (n, ω)) Xs (n, ω) + v (n, ω) k) P :=
    (adaptive_energy_measurable (D k).standing.measurable
      ((D k).prior.continuousOn.integrableOn_compact (D k).standing.compact) hiid hb n).add (hv k)
  simp only [scaledOdds, log_odds, Pi.add_apply]
  exact ((hm j).sub (hm i)).div hb

theorem scaledOdds_limit [Nonempty I] {i j : I} (Ai : (D i).Atlas) (Aj : (D j).Atlas)
    (hiid : IsIIDSample q Xs P) (hb : ResponseWindow (inProbability P) b)
    (he : Ai.influence =ᵐ[q] Aj.influence) {r : ℝ}
    (hr : Tendsto (fittedOdds D i j Xs b v) (inProbability P) (𝓝 r)) :
    Tendsto (fun x => scaledOdds D i j Xs b v x - r -
      (Ai.quadraticScore Xs x - Aj.quadraticScore Xs x)) (inProbability P) (𝓝 0) := by
  have ht := (hr.sub_const r).add (Ai.centeredOdds_limit Aj hiid hb)
  rw [sub_self, add_zero] at ht
  refine ht.congr' ?_
  filter_upwards [Ai.same_scores Aj hiid he, ((D i).tempering_invLog hiid one_pos).valid,
    ((D j).tempering_invLog hiid one_pos).valid] with x hx hi hj
  simp only [scaledOdds, log_odds_fitted D i j hi hj, fittedOdds, hx, sub_self, mul_zero,
    zero_div, zero_add, add_div]
  ring

namespace ChartLaw

def comparison (A : ∀ i, (D i).Atlas) (i j : I) :=
  coordinate A i - coordinate A j

theorem comparison_symm (A : ∀ i, (D i).Atlas) (i j : I) (x y : ChartSpace A) :
    comparison A i j x y = comparison A i j y x := by
  exact congrArg₂ (· - ·) ((A i).covarianceForm_symm (x i) (y i))
    ((A j).covarianceForm_symm (x j) (y j))

theorem comparison_eq (A : ∀ i, (D i).Atlas) (i j : I) (z : ChartSpace A) :
    comparison A i j z z = (A i).varianceForm (z i) - (A j).varianceForm (z j) :=
  congrArg₂ (· - ·) (coordinate_self A i z) (coordinate_self A j z)

theorem comparison_zero (A : ∀ i, (D i).Atlas) (i j : I) :
    uncurry (kernel A (comparison A i j) (comparison_symm A i j)).val =ᵐ[q.prod q] 0 ↔
      uncurry (A i).pair.val =ᵐ[q.prod q] uncurry (A j).pair.val :=
  (A i).pair_diff_iff (A j)

variable {J : Type*} [Finite J] (h : ChartLaw A Xs P μ) (hiid : IsIIDSample q Xs P)
  (i j : J → I)

include h hiid

/-- Actual log posterior odds at any finite list of thresholds.
The fitted offsets are allowed to converge to different constants.
Zero thresholds at positive power give ordinary posterior rankings. -/
theorem odds_probability [Nonempty I] (a r : J → ℝ)
    (hb : ResponseWindow (inProbability P) b)
    (hm : ∀ n, AEMeasurable (fun ω => b (n, ω)) P)
    (hv : ∀ n k, AEMeasurable (fun ω => v (n, ω) k) P)
    (he : ∀ k, (A (i k)).influence =ᵐ[q] (A (j k)).influence)
    (hr : ∀ k, Tendsto (fittedOdds D (i k) (j k) Xs b v) (inProbability P) (𝓝 (r k)))
    (hne : ∀ k, a k ≠ r k ∨
      ¬ uncurry (A (i k)).pair.val =ᵐ[q.prod q] uncurry (A (j k)).pair.val) :
    Tendsto (fun n => P.real {ω | ∀ k, a k < scaledOdds D (i k) (j k) Xs b v (n, ω)}) atTop
      (𝓝 (μ.real {z | ∀ k, a k - r k < comparison A (i k) (j k) z z})) := by
  let Y (n : ℕ) (ω : Ω) (k : J) := scaledOdds D (i k) (j k) Xs b v (n, ω) - r k
  have ht := h.strict_probability hiid (fun k => comparison A (i k) (j k))
    (fun k => comparison_symm A (i k) (j k)) (fun k => a k - r k) (Y := Y)
    (fun n => AEMeasurable.of_eval fun k =>
      (measurable_scaledOdds D (i k) (j k) hiid (hm n) (hv n)).sub_const _)
    (fun k => by
      simp only [comparison_eq]
      exact scaledOdds_limit (A (i k)) (A (j k)) hiid hb (he k) (hr k))
    (fun k => by simpa only [comparison_zero, sub_ne_zero] using hne k)
  simpa only [Y, sub_lt_sub_iff_right] using ht

omit hiid in
/-- Joint law of the high switches after the fitted roots and
linear terms cancel. The charges may differ across pairs, as may
the windows in which the respective switches take place. -/
theorem switch_limit {s : J → ℕ × Ω → ℝ}
    (contest : ∀ k, (D (i k)).Contest (D (j k)) Xs P)
    (hs : ∀ k, ResponseWindow (inProbability P) (fun x => s k x / x.1))
    (hm : ∀ k n, AEMeasurable (fun ω => s k (n, ω)) P)
    (he : ∀ k, (A (i k)).influence =ᵐ[q] (A (j k)).influence) :
    TendstoInDistribution (fun n ω k => (D (i k)).fineMove (D (j k)) Xs (s k) (n, ω))
      atTop (fun z k => comparison A (i k) (j k) z z) (fun _ => P) μ := by
  let := Fintype.ofFinite J
  let g (z : ChartSpace A) (k : J) := comparison A (i k) (j k) z z
  have hc : Continuous g := continuous_pi fun _ => quadratic_continuous _
  let u (x : ℕ × Ω) (k : J) := (D (i k)).fineMove (D (j k)) Xs (s k) x
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ (h.limit.continuous_comp hc)
    ((tendsto_inProbability_iff (f := fun x => u x - g (fields A Xs x.1 x.2)) (a := 0)).mp
      (tendsto_pi_nhds.mpr fun k => ?_))
    (fun n => AEMeasurable.of_eval fun k => (contest k).measurable_fineMove (hm k n))
  simp only [u, g, Pi.sub_apply, comparison_eq, Pi.zero_apply]
  exact (contest k).pair_move (A (i k)) (A (j k)) (hs k) (he k)

/-- The probabilities of strict inequalities for the crossing
locations themselves. Exact ties in the quadratic term are allowed
away from a zero threshold. -/
theorem switch_probability {s : J → ℕ × Ω → ℝ}
    (contest : ∀ k, (D (i k)).Contest (D (j k)) Xs P)
    (hs : ∀ k, ResponseWindow (inProbability P) (fun x => s k x / x.1))
    (hm : ∀ k n, AEMeasurable (fun ω => s k (n, ω)) P)
    (he : ∀ k, (A (i k)).influence =ᵐ[q] (A (j k)).influence)
    (a : J → ℝ)
    (hne : ∀ k, a k ≠ 0 ∨
      ¬ uncurry (A (i k)).pair.val =ᵐ[q.prod q] uncurry (A (j k)).pair.val) :
    Tendsto (fun n => P.real {ω | ∀ k, a k <
      (D (i k)).fineMove (D (j k)) Xs (s k) (n, ω)}) atTop
      (𝓝 (μ.real {z | ∀ k, a k < comparison A (i k) (j k) z z})) := by
  refine h.strict_probability hiid (fun k => comparison A (i k) (j k))
    (fun k => comparison_symm A (i k) (j k)) a
    (fun n => AEMeasurable.of_eval fun k => (contest k).measurable_fineMove (hm k n))
    (fun k => ?_) (fun k => by simpa only [comparison_zero] using hne k)
  simp only [comparison_eq]
  exact (contest k).pair_move (A (i k)) (A (j k)) (hs k) (he k)

/-- At zero threshold there is a deterministic direction, with
strict inequality almost surely, exactly for a strict comparison in
the positive semidefinite order on the original pair kernels. -/
theorem wins_iff (u v : I) :
    (∀ᵐ z ∂μ, 0 < comparison A u v z z) ↔
      ((A u).pair.diff (A v).pair).Positive ∧
        ¬ uncurry (A u).pair.val =ᵐ[q.prod q] uncurry (A v).pair.val := by
  have hp := h.positive_iff hiid (comparison A u v) (comparison_symm A u v)
  have hz := h.zero_iff hiid (comparison A u v) (comparison_symm A u v)
  rw [comparison_zero] at hz
  constructor
  · intro hs
    refine ⟨hp.mp (hs.mono fun _ hx => hx.le), fun he => ?_⟩
    obtain ⟨_, hx, hy⟩ := (hs.and (hz.mpr he)).exists
    exact hx.ne' hy
  rintro ⟨hn, he⟩
  have h₁ := h.no_tie hiid (comparison A u v) (comparison_symm A u v) 0
    (.inr (by rwa [comparison_zero]))
  exact ((hp.mpr hn).and h₁).mono fun _ hz => lt_of_le_of_ne hz.1 hz.2.symm

end ChartLaw
end Basin
end Rati.SLT.Phase
