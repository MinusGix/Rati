/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.PairKernel
import RatiSLT.Analytic.WBICLimit
import RatiSLT.Analytic.LevelTrace
import RatiSLT.Analytic.Displacement

/-!
# Which competing singularities have the same quadratic response?

Polarize the order-one correction to WBIC. The resulting pair kernel
is intrinsic. A hard sublevel formula recovers it without choosing a
resolution. We prove an equivalence between agreement of these kernels
and asymptotic agreement of the sample statistics, without requiring
a fourth moment of the observations. In fact any deterministic limiting
difference forces exact agreement at every sample size on a single
conull event, even if the singularity types differ.
-/

noncomputable section
namespace Rati.SLT.Phase

open Filter Topology MeasureTheory ProbabilityTheory Set Real Function SingularLearningTheory
open scoped ENNReal

variable {Ω X : Type*} [MeasurableSpace Ω] [MeasurableSpace X]
  {q : Measure X} {P : Measure Ω} {Xs : ℕ → Ω → X}

theorem Uniform.mono {Y Z : ℕ → Ω → ℝ} (h : UniformIntegrable Y 1 P)
    (hm : ∀ n, AEStronglyMeasurable (Z n) P)
    (he : ∀ n, ∀ᵐ ω ∂P, ‖Z n ω‖ ≤ ‖Y n ω‖) : UniformIntegrable Z 1 P := by
  refine ⟨unifIntegrable_iff.mpr ?_, lt_of_le_of_lt (iSup_mono fun n =>
    eLpNorm_mono_ae (hm n) (he n)) h.iSup_eLpNorm_lt⟩
  intro ε hε
  obtain ⟨δ, hδ, hd⟩ := unifIntegrable_iff.mp h.unifIntegrable ε hε
  exact ⟨δ, hδ, fun n s hs => (eLpNorm_mono_ae (hm n).restrict
    (ae_restrict_of_ae (he n))).trans (hd n s hs)⟩

namespace Basin

open Radial

variable {B C : Basin q}

namespace Atlas

variable [IsProbabilityMeasure q] (A : B.Atlas)
local notation "T" => projection A.R.toResolutionAtlas
local notation "E" => A.R.ChartFunctions

/-- The symmetric bilinear form whose diagonal is the quadratic
correction. Either slot may be averaged against arbitrary data. -/
def covarianceForm : E →L[ℝ] E →L[ℝ] ℝ :=
  (B.lam / 2 / T 1) •
    (((ContinuousLinearMap.compL ℝ E E ℝ) T).comp (ContinuousLinearMap.mul ℝ E)) -
  (2:ℝ) • A.correction.smulRight A.correction

theorem covarianceForm_eq (a b : E) :
    A.covarianceForm a b = B.lam / 2 / T 1 * T (a*b) - 2 * (A.correction a * A.correction b) :=
  rfl

theorem covarianceForm_symm (a b : E) : A.covarianceForm a b = A.covarianceForm b a := by
  rw [covarianceForm_eq, covarianceForm_eq, mul_comm b a,
    mul_comm (A.correction b) (A.correction a)]

theorem covarianceForm_self (a : E) :
    A.covarianceForm a a = A.varianceForm a := by
  rw [A.covarianceForm_eq, varianceForm, A.radialSquare_eq, ← sq a, ← sq (A.correction a)]
  ring

/-- The second influence kernel. Its rows are centered, and it is
integrable both on the diagonal and on independent pairs. -/
def pair : PairKernel q :=
  .ofBilinear A.covarianceForm A.covarianceForm_symm A.measurable_innovation
    A.memLp_innovation A.mean_innovation

theorem pair_eq (x y : X) : A.pair.val x y =
    B.lam / 2 / T 1 * T (A.innovation x * A.innovation y) -
      2 * (A.influence x * A.influence y) := rfl

theorem pair_self (x : X) : A.pair.val x x = A.varianceForm (A.innovation x) :=
  A.covarianceForm_self _

omit [MeasurableSpace Ω] in
theorem quadraticScore_eq (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    A.quadraticScore Xs x = A.pair.statistic Xs x := by
  rw [quadraticScore, ← covarianceForm_self, field_eq]
  exact PairKernel.ofBilinear_statistic A.covarianceForm A.covarianceForm_symm
    A.measurable_innovation A.memLp_innovation A.mean_innovation Xs x

theorem trace_eq :
    A.pair.trace = B.lam / 2 / T 1 * T (∫ x, A.innovation x ^ 2 ∂q) -
      2 * Var[A.influence; q] := by
  rw [variance_of_integral_eq_zero A.measurable_influence.aemeasurable A.mean_influence,
    ← (T).integral_comp_comm A.integrable_square, ← integral_const_mul, ← integral_const_mul,
    ← integral_sub (((T).integrable_comp A.integrable_square).const_mul _)
      (A.memLp_influence.integrable_sq.const_mul _)]
  exact integral_congr_ae (.of_forall fun x => by simp only [pair_eq, sq])

theorem trace_nonneg : 0 ≤ A.pair.trace :=
  integral_nonneg fun x => (A.pair_self x).symm ▸ A.varianceForm_nonneg (A.innovation x)

theorem trace_zero_iff :
    A.pair.trace = 0 ↔ ∀ᵐ x ∂q, T (A.innovation x ^ 2) = 0 := by
  have h (x) : 0 ≤ A.pair.val x x := by rw [pair_self]; exact A.varianceForm_nonneg _
  rw [PairKernel.trace, integral_eq_zero_iff_of_nonneg (fun x => h x) A.pair.diagonal]
  simp only [EventuallyEq, Pi.zero_apply, A.pair_self, A.varianceForm_zero_iff]

/-- Sharp realizable upper bound on the mean correction after
accounting for the variance of the first influence. -/
theorem trace_bound (h : B.RatioBound) :
    A.pair.trace ≤ B.lam - 2 * Var[A.influence; q] := by
  have hp := A.mass_pos
  have ht : T (∫ x, A.innovation x ^ 2 ∂q) ≤ T ((2:ℝ) • (1:E)) := by
    refine projection_mono _ fun α v => ?_
    rw [square_face]
    simpa only [Pi.smul_apply, Pi.one_apply, ContinuousMap.smul_apply,
      ContinuousMap.one_apply, smul_eq_mul, mul_one] using
        A.face_moment h α _ (A.R.monomial_primaryZero_eq_zero α v)
  rw [A.trace_eq]
  have hl := B.positive_type.1
  rw [sub_le_sub_iff_right]
  refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ B.lam / 2 / T 1)).trans_eq ?_
  rw [map_smul, smul_eq_mul]
  field_simp

variable [IsProbabilityMeasure P]

theorem mean_quadraticScore (hiid : IsIIDSample q Xs P) {n : ℕ} (hn : 0 < n) :
    (∫ ω, A.quadraticScore Xs (n, ω) ∂P) = A.pair.trace := by
  simp only [quadraticScore_eq]
  exact A.pair.mean hiid hn

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem field_measurable (hiid : IsIIDSample q Xs P) (n : ℕ) :
    Measurable (fun ω => A.field Xs (n, ω)) := by
  simp only [field_eq]
  refine (measurable_const (a := (√n)⁻¹)).smul ?_
  exact Finset.measurable_fun_sum (Finset.range n) fun i _ =>
    A.measurable_innovation.comp (hiid.measurePreserving i).measurable

/-- Uniform integrability on the observation sample. No fourth
moment or pointwise bound on the innovation is used. -/
theorem field_uniform (hiid : IsIIDSample q Xs P) :
    UniformIntegrable (fun n ω => ‖A.field Xs (n, ω)‖^2) 1 P := by
  have hm (i : ℕ) := (hiid.measurePreserving i).measurable
  have hl (i : ℕ) := (hiid.measurePreserving i).map_eq
  obtain ⟨P', hP', ⟨U⟩⟩ := A.L.exists_empiricalProcessLimit_chart hm hl hiid.indep
  refine Uniform.mono (A.chart_uniform hiid U)
    (fun n => ((A.field_measurable hiid n).norm.pow_const _).aestronglyMeasurable) ?_
  intro n
  filter_upwards [A.L.toResolvedLikelihood.ae_chartProcess_eq U n] with ω hω
  change A.field Xs (n, ω) = _ at hω
  rw [hω, norm_neg, norm_eq_abs, norm_eq_abs, abs_of_nonneg (sq_nonneg _),
    abs_of_nonneg (sq_nonneg _)]
  refine pow_le_pow_left₀ (norm_nonneg _) ?_ _
  refine (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr fun α =>
    (ContinuousMap.norm_le _ (norm_nonneg _)).mpr fun u => ?_
  exact ContinuousMap.norm_coe_le_norm (U.Ψ n ω) ⟨α, u⟩

theorem quadratic_uniform (hiid : IsIIDSample q Xs P) :
    UniformIntegrable (fun n ω => A.quadraticScore Xs (n, ω)) 1 P := by
  obtain ⟨c, _, hc⟩ := A.varianceForm_bound_norm
  refine Uniform.mono (Uniform.mul (A.field_uniform hiid) c)
    (fun n => (A.varianceForm_continuous.measurable.comp
      (A.field_measurable hiid n)).aestronglyMeasurable) (fun n => .of_forall fun ω => ?_)
  rw [quadraticScore, norm_eq_abs, abs_of_nonneg (A.varianceForm_nonneg _), norm_eq_abs]
  exact (hc _).trans (le_abs_self _)

theorem quadratic_diff_uniform (F : C.Atlas) (hiid : IsIIDSample q Xs P) :
    UniformIntegrable (fun n ω => (A.pair.diff F.pair).statistic Xs (n, ω)) 1 P := by
  have hu := Uniform.add (A.quadratic_uniform hiid) (Uniform.mul (F.quadratic_uniform hiid) (-1))
  refine hu.ae_eq fun n => .of_forall fun ω => ?_
  simp only [Pi.add_apply, neg_one_mul, PairKernel.statistic_diff,
    quadraticScore_eq, sub_eq_add_neg]

/-- Independent resolutions can be combined even if their charts
have different dimensions and different numbers of components. -/
theorem pair_factors (F : C.Atlas) : (A.pair.diff F.pair).Factors
    (fun x => (A.innovation x, F.innovation x)) := by
  intro x
  exact ⟨fun z => A.covarianceForm (A.innovation x) z.1 -
    F.covarianceForm (F.innovation x) z.2,
    ((A.covarianceForm _).continuous.comp continuous_fst).sub
      ((F.covarianceForm _).continuous.comp continuous_snd), fun _ => rfl⟩

theorem pair_diff_iff (F : C.Atlas) :
    uncurry (A.pair.diff F.pair).val =ᵐ[q.prod q] 0 ↔
      uncurry A.pair.val =ᵐ[q.prod q] uncurry F.pair.val := by
  simp only [EventuallyEq, uncurry, PairKernel.diff, Pi.zero_apply, sub_eq_zero]

/-- Any asymptotically deterministic difference between quadratic
scores is zero, exactly when the kernels agree under independent
sampling. -/
theorem quadratic_difference_iff (F : C.Atlas) (hiid : IsIIDSample q Xs P) (d : ℝ) :
    Tendsto (fun x => A.quadraticScore Xs x - F.quadraticScore Xs x)
      (inProbability P) (𝓝 d) ↔ uncurry A.pair.val =ᵐ[q.prod q] uncurry F.pair.val ∧ d = 0 := by
  have he := (A.pair.diff F.pair).constant_iff hiid
    (A.measurable_innovation.prodMk F.measurable_innovation) (A.pair_factors F)
    (A.quadratic_diff_uniform F hiid) d
  rw [A.pair_diff_iff] at he
  simpa only [show (A.pair.diff F.pair).statistic Xs = fun x =>
    A.pair.statistic Xs x - F.pair.statistic Xs x from funext (A.pair.statistic_diff F.pair Xs),
    quadraticScore_eq] using he

omit [IsProbabilityMeasure P] in
/-- Agreement holds already at finite dates on any stream with the
correct one-point marginals. No independence is needed here. -/
theorem quadratic_exact (F : C.Atlas)
    (h : uncurry A.pair.val =ᵐ[q.prod q] uncurry F.pair.val)
    (hi : ∀ i, MeasurePreserving (Xs i) P q) :
    ∀ᵐ ω ∂P, ∀ n, A.quadraticScore Xs (n, ω) = F.quadraticScore Xs (n, ω) := by
  obtain ⟨S, hs, hh⟩ := (A.pair.diff F.pair).square
    (A.measurable_innovation.prodMk F.measurable_innovation) (A.pair_factors F)
      ((A.pair_diff_iff F).mpr h)
  simpa only [quadraticScore_eq, PairKernel.statistic_diff, sub_eq_zero] using
    (A.pair.diff F.pair).on_stream hi hs hh

end Atlas

/-- A chart-free pair score using only means over the hard sublevel
K ≤ ε and the certified learning coefficient. -/
def levelPair (B : Basin q) (ε : ℝ) (p : X × X) :=
  (B.lam+1)/2 * (B.sublevelMean (B.centeredLog p.1 * B.centeredLog p.2) ε / ε) -
    2 * (B.levelScore ε p.1 * B.levelScore ε p.2)

namespace Atlas

variable [IsProbabilityMeasure q] (A : B.Atlas)

/-- A joint almost-everywhere formula without any identification
of the two independent draws at boundary points. -/
theorem pair_limit : ∀ᵐ p ∂q.prod q,
    Tendsto (fun ε => B.levelPair ε p) (𝓝[>] 0) (𝓝 (uncurry A.pair.val p)) := by
  have hu := A.mark_ae.and A.level_limit
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hu,
    Measure.quasiMeasurePreserving_snd.ae hu] with p hx hy
  obtain ⟨⟨M, D, hd, h⟩, lx⟩ := hx
  obtain ⟨⟨M', D', hd', h'⟩, ly⟩ := hy
  have hm := h.mul h' (by norm_num) (by norm_num) hd
  rw [show (1/2+1/2:ℝ) = 1 by norm_num] at hm
  have ht := ((hm.sublevel_mean zero_le_one (mul_nonneg hd hd')).const_mul ((B.lam+1)/2)).sub
    ((lx.mul ly).const_mul 2)
  simp only [rpow_one] at ht
  simp only [uncurry, A.pair_eq, levelPair]
  convert ht using 2
  have hp := B.positive_type.1
  have h₁ := A.mass_pos
  field_simp

/-- An exact comparison expressed using the original prior. -/
theorem levelPair_iff (F : C.Atlas) :
    (∀ᵐ p ∂q.prod q, Tendsto (fun ε => B.levelPair ε p - C.levelPair ε p) (𝓝[>] 0) (𝓝 0)) ↔
      uncurry A.pair.val =ᵐ[q.prod q] uncurry F.pair.val := by
  constructor
  · intro h
    filter_upwards [A.pair_limit, F.pair_limit, h] with p ha hf hp
    exact sub_eq_zero.mp (tendsto_nhds_unique (ha.sub hf) hp)
  intro h
  filter_upwards [A.pair_limit, F.pair_limit, h] with p ha hf hp
  simpa only [hp, sub_self] using ha.sub hf

theorem pair_intrinsic (F : B.Atlas) :
    uncurry A.pair.val =ᵐ[q.prod q] uncurry F.pair.val := by
  apply (A.levelPair_iff F).mp
  exact .of_forall fun _ => by simp only [sub_self]; exact tendsto_const_nhds

end Atlas

/-- Log posterior odds after removing the prior, empirical
references, and the two *exact* population excess evidences. -/
def centeredOdds (B C : Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  log (B.relative (b x) Xs x / B.population (x.1*b x)) -
    log (C.relative (b x) Xs x / C.population (x.1*b x))

/-- Remove the finite-size pole correction before comparing the
random parts of two extensive training errors. -/
def trainingRemainder (B : Basin q) (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  B.centeredTraining Xs b x + ((B.m:ℝ)-1)/(b x * log x.1)

namespace Atlas

variable [IsProbabilityMeasure q] [IsProbabilityMeasure P] (A : B.Atlas) (F : C.Atlas)
  {b Y : ℕ × Ω → ℝ}

theorem same_scores (hiid : IsIIDSample q Xs P) (h : A.influence =ᵐ[q] F.influence) :
    A.score Xs =ᶠ[inProbability P] F.score Xs := by
  refine eventually_of_ae (.of_forall fun n => ?_)
  filter_upwards [ae_all_iff.mpr fun i =>
    (hiid.measurePreserving i).quasiMeasurePreserving.ae h] with ω hw
  simp only [score_eq, show ∀ i, A.influence (Xs i ω) = F.influence (Xs i ω) from hw]

/-- A nonzero multiple of the diverging linear term plus the
quadratic correction has a deterministic limit iff both kernels
agree. The result applies to log odds and to either Gibbs error. -/
theorem deterministic_iff (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) {u : ℝ} (hu : u ≠ 0)
    (he : Tendsto (fun x => Y x - (u * (A.score Xs x - F.score Xs x) / √(b x) +
      (A.quadraticScore Xs x - F.quadraticScore Xs x))) (inProbability P) (𝓝 0)) (d : ℝ) :
    Tendsto Y (inProbability P) (𝓝 d) ↔
      A.influence =ᵐ[q] F.influence ∧ uncurry A.pair.val =ᵐ[q.prod q] uncurry F.pair.val ∧
        d = 0 := by
  rw [← A.quadratic_difference_iff F hiid]
  constructor
  · intro hy
    have hw := hy.sub he
    simp only [sub_zero, sub_sub_cancel] at hw
    have hq := (A.quadraticScore_tight hiid).sub (F.quadraticScore_tight hiid)
    have hs := hb.zero.sqrt
    rw [sqrt_zero] at hs
    have ht := ((hw.mul hs).sub (hq.mul_vanishing hs)).div_const u
    rw [mul_zero, sub_zero, zero_div] at ht
    have h : A.influence =ᵐ[q] F.influence := by
      apply (A.score_difference_iff F hiid).mp
      refine ht.congr' ?_
      filter_upwards [hb.pos] with x hx
      rw [add_mul, add_sub_cancel_right, div_mul_cancel₀ _ (sqrt_pos.mpr hx).ne',
        mul_div_cancel_left₀ _ hu]
    refine ⟨h, hw.congr' ?_⟩
    filter_upwards [A.same_scores F hiid h] with x hx
    rw [hx, sub_self, mul_zero, zero_div, zero_add]
  · rintro ⟨h, hq⟩
    have ht := he.add hq
    rw [zero_add] at ht
    refine ht.congr' ?_
    filter_upwards [A.same_scores F hiid h] with x hx
    rw [hx, sub_self, mul_zero, zero_div, zero_add, sub_add_cancel]

/-- Second-order posterior odds after subtraction of the exact
population baseline. The two basins may have different pole types. -/
theorem centeredOdds_limit (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) :
    Tendsto (fun x => B.centeredOdds C Xs b x / b x -
      (2 * (A.score Xs x - F.score Xs x) / √(b x) +
      (A.quadraticScore Xs x - F.quadraticScore Xs x))) (inProbability P) (𝓝 0) := by
  have h := (A.evidence_response hiid hb).sub (F.evidence_response hiid hb)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [hb.pos] with x hx
  simp only [centeredOdds]
  generalize hv : √(b x) = v
  have hv' : 0 < v := hv ▸ sqrt_pos.mpr hx
  have hs := sq_sqrt hx.le
  rw [hv] at hs
  rw [← hs]
  field_simp
  ring

theorem centeredOdds_iff (hiid : IsIIDSample q Xs P)
    (hb : ResponseWindow (inProbability P) b) (d : ℝ) :
    Tendsto (fun x => B.centeredOdds C Xs b x / b x) (inProbability P) (𝓝 d) ↔
      A.influence =ᵐ[q] F.influence ∧ uncurry A.pair.val =ᵐ[q.prod q] uncurry F.pair.val ∧
        d = 0 :=
  A.deterministic_iff F hiid hb (u := 2) two_ne_zero (A.centeredOdds_limit F hiid hb) d

/-- Identical criterion for WBIC with both deterministic pole
terms removed. Equivalently one can test both hard sublevel means. -/
theorem trainingRemainder_iff (hiid : IsIIDSample q Xs P)
    (hb : WBICWindow (inProbability P) b) (d : ℝ) :
    Tendsto (fun x => B.trainingRemainder Xs b x - C.trainingRemainder Xs b x)
      (inProbability P) (𝓝 d) ↔
      A.influence =ᵐ[q] F.influence ∧ uncurry A.pair.val =ᵐ[q.prod q] uncurry F.pair.val ∧
        d = 0 := by
  have he := (F.wbic_limit hiid hb).sub (A.wbic_limit hiid hb)
  rw [sub_self] at he
  have h := A.deterministic_iff F (Y := fun x => -(B.trainingRemainder Xs b x -
    C.trainingRemainder Xs b x)) hiid (.of_wbic hb) (u := 1) one_ne_zero
    (he.congr fun x => by simp only [wbic, trainingRemainder, centeredTraining]; ring) (-d)
  rw [neg_eq_zero] at h
  exact Iff.trans ⟨fun ht => ht.neg, fun ht => by simpa only [neg_neg] using ht.neg⟩ h

/-- At a constant multiple of the usual WBIC power the *uncorrected*
difference after removing just the RLCT has a deterministic limit
exactly when the two influence kernels agree. Its only possible value
is then determined by multiplicity. -/
theorem constant_gap_iff (hiid : IsIIDSample q Xs P) {a : ℝ} (ha : 0 < a)
    (hb : Tendsto (fun x => b x * log x.1) (inProbability P) (𝓝 a)) (d : ℝ) :
    Tendsto (fun x => B.centeredTraining Xs b x - C.centeredTraining Xs b x)
      (inProbability P) (𝓝 d) ↔
      A.influence =ᵐ[q] F.influence ∧ uncurry A.pair.val =ᵐ[q.prod q] uncurry F.pair.val ∧
        d = ((C.m:ℝ) - B.m) / a := by
  have hh := (tendsto_const_nhds (x := (C.m:ℝ) - B.m)).div hb ha.ne'
  have hw := WBICWindow.of_limit horizon ha hb
  rw [← sub_eq_zero, ← A.trainingRemainder_iff F hiid hw]
  constructor
  · intro h
    exact (h.sub hh).congr fun _ => by simp only [Pi.div_apply, trainingRemainder]; ring
  · intro h
    have hu := h.add hh
    rw [sub_add_cancel] at hu
    exact hu.congr fun _ => by simp only [Pi.div_apply, trainingRemainder]; ring

end Atlas

variable [IsProbabilityMeasure q] {x : ℕ × Ω} {b : ℕ × Ω → ℝ}

omit [MeasurableSpace Ω] in
/-- Exact log odds in any finite competition, allowing arbitrary
additive charges. The only error in the fitted odds is the difference
of the two log evidence responses. -/
theorem log_odds_fitted {I : Type*} [Fintype I] [Nonempty I] (D : I → Basin q) (i j : I)
    (hi : (D i).Valid Xs x) (hj : (D j).Valid Xs x) (b : ℕ × Ω → ℝ) (v : I → ℝ) :
    log (posterior (energies D (b x) Xs x + v) i / posterior (energies D (b x) Xs x + v) j) =
      (D j).fitted Xs x (x.1 * b x) + v j -
      ((D i).fitted Xs x (x.1 * b x) + v i) + (D i).centeredOdds (D j) Xs b x := by
  rw [log_odds, Pi.add_apply, Pi.add_apply, energies, energies, hi.energy_identity,
    hj.energy_identity, fitted_eq, fitted_eq, centeredOdds,
    log_div (hi.positive _).ne' ((D i).population_pos _).ne',
    log_div (hj.positive _).ne' ((D j).population_pos _).ne']
  ring

namespace Atlas

variable (A : B.Atlas)

/-- Detecting a missing quadratic term without either a resolution
or an empirical posterior. The absolute value prevents cancellation
between oppositely oriented parts of a face. -/
theorem absolute_level_iff :
    (∀ᵐ x ∂q, Tendsto (fun ε => B.sublevelMean |B.centeredLog x| ε / √ε)
      (𝓝[>] 0) (𝓝 0)) ↔ A.pair.trace = 0 := by
  have hl := B.positive_type.1
  have hp := A.mass_pos
  rw [A.trace_zero_iff]
  refine eventually_congr (A.mark_ae.mono fun x hx => ?_)
  obtain ⟨M, D, hd, h⟩ := hx
  rw [show (fun ε => B.sublevelMean |B.centeredLog x| ε / √ε) =
    (fun ε => B.sublevelMean |B.centeredLog x| ε / ε ^ ((1:ℝ)/2)) by
      simp only [sqrt_eq_rpow], h.absolute_iff_square (by norm_num) hd]
  have hs := h.square_mean (by norm_num) hd
  have ha : B.lam / (B.lam + 2 * (1 / 2)) ≠ 0 := by positivity
  constructor
  · intro he
    exact (div_eq_zero_iff.mp
      ((mul_eq_zero.mp (tendsto_nhds_unique hs he)).resolve_left ha)).resolve_right hp.ne'
  intro he
  simpa only [he, zero_div, mul_zero] using hs

theorem quadratic_zero_iff [IsProbabilityMeasure P] (hiid : IsIIDSample q Xs P) :
    Tendsto (A.quadraticScore Xs) (inProbability P) (𝓝 0) ↔ A.pair.trace = 0 := by
  constructor
  · intro h
    have he : A.quadraticScore Xs = A.pair.statistic Xs :=
      funext (A.quadraticScore_eq Xs)
    have hu := A.quadratic_uniform hiid
    rw [he] at h hu
    exact (A.pair.identify hiid hu h).2
  intro h
  refine tendsto_const_nhds.congr' (eventually_of_ae ?_)
  filter_upwards [eventually_gt_atTop 0] with n hn
  have ht := (A.mean_quadraticScore hiid hn).trans h
  have hi : Integrable (fun ω => A.quadraticScore Xs (n, ω)) P :=
    Uniform.integrable (A.quadratic_uniform hiid) n
  have hv := (integral_eq_zero_iff_of_nonneg (fun _ => A.varianceForm_nonneg _) hi).mp ht
  exact hv.symm

end Atlas
end Basin
end Rati.SLT.Phase
