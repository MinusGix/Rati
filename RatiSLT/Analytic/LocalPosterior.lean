/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.LocalBasins
import RatiSLT.LossWeight

/-!
# Posterior mass of genuine neighborhoods

Restrict a certified prior to a measurable region with known local
type. The new experiment uses the same data and the very same
likelihood. The two extensive terms thus cancel exactly, even in a
misspecified model. This comparison applies at a random effective
scale and to regions with rough boundaries.

The compact parameter space enters only through the original
Watanabe hypotheses. The new prior can be nonsmooth.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Modification

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open scoped ENNReal
open Asymptotics Metric

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X}
  {B : Basin q} (M N : B.Modification) {Xs : ℕ → Ω → X}
  {E : Set (Fin B.d → ℝ)} {l m : ℝ}

/-- Actual prior, with the ambient domain restriction included. -/
def prior := (priorMeasure M.density univ).restrict B.W

theorem finite : priorMeasure M.density univ B.W ≠ ∞ := by
  rw [priorMeasure,Measure.restrict_univ,withDensity_apply _ B.standing.compact.measurableSet]
  exact ne_of_lt (lt_of_le_of_lt (lintegral_mono fun w => Real.ofReal_le_eNorm (M.density w))
    M.integrable.hasFiniteIntegral)

instance : IsFiniteMeasure M.prior := by
  constructor
  rw [prior,Measure.restrict_apply MeasurableSet.univ,univ_inter]
  exact lt_top_iff_ne_top.mpr M.finite

theorem prior_ae : ∀ᵐ w ∂M.prior, w ∈ B.W :=
  ae_restrict_mem B.standing.compact.measurableSet

theorem support_subset : M.prior.support ⊆ B.W :=
  Measure.support_subset_of_isClosed B.standing.compact.isClosed M.prior_ae

theorem balls {w} (h : HasLLCExponentsAt M.prior B.excess w l m) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ), HasLLCExponentsOn (priorMeasure M.density univ)
      (B.W ∩ closedBall w δ) B.excess l m := by
  filter_upwards [h] with δ hδ
  have he : sublevelVol M.prior (closedBall w δ) B.excess =
      sublevelVol (priorMeasure M.density univ) (B.W ∩ closedBall w δ) B.excess := by
    funext ε
    rw [sublevelVol,sublevelVol,prior,Measure.restrict_apply' B.standing.compact.measurableSet,
      inter_comm _ B.W,inter_assoc]
  rw [HasLLCExponentsOn,← he]
  exact hδ

theorem law_indicator (hE : MeasurableSet E)
    (h : HasLLCExponentsOn (priorMeasure M.density univ) (B.W ∩ E) B.excess l m) :
    HasLLCExponentsOn (priorMeasure (E.indicator M.density) univ) B.W B.excess l m := by
  have he : priorMeasure (E.indicator M.density) univ =
      (priorMeasure M.density univ).restrict E := by
    rw [priorMeasure,priorMeasure,Measure.restrict_univ,
      restrict_withDensity hE,← withDensity_indicator hE]
    congr 1
    ext w
    by_cases hw : w ∈ E <;> simp [hw]
  have hf : sublevelVol (priorMeasure (E.indicator M.density) univ) B.W B.excess =
      sublevelVol (priorMeasure M.density univ) (B.W ∩ E) B.excess := by
    funext ε
    rw [he,sublevelVol,sublevelVol,Measure.restrict_apply' hE,inter_right_comm]
  rw [HasLLCExponentsOn,hf]
  exact h

/-- A bona fide prior modification, eligible for competing-model
selection without imposing new standing assumptions on the boundary. -/
def restrict (hE : MeasurableSet E)
    (h : HasLLCExponentsOn (priorMeasure M.density univ) (B.W ∩ E) B.excess l m) :
    B.Modification where
  density := E.indicator M.density
  integrable := M.integrable.indicator hE
  nonneg := M.nonneg.mono fun w hw => by
    by_cases he : w ∈ E <;> simp [he,hw]
  support := M.support.mono fun w hw he => by
    by_cases h' : w ∈ E <;> simp [h',hw he]
  lam := l
  mult := m
  law := M.law_indicator hE h

/-- Empirical posterior integral of a cost. -/
def test (g : (Fin B.d → ℝ) → ℝ) (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  temperedCost B.p B.W M.density g (b x) Xs x.1 x.2

/-- Empirical posterior probability of a region. -/
def mass (E : Set (Fin B.d → ℝ)) (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) :=
  M.test (E.indicator 1) b Xs

theorem mass_eq (hE : MeasurableSet E)
    (h : HasLLCExponentsOn (priorMeasure M.density univ) (B.W ∩ E) B.excess l m)
    (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    M.mass E b Xs x = (M.restrict hE h).value (b x) Xs x / M.value (b x) Xs x := by
  have hi : E.indicator 1 * M.density = E.indicator M.density := by
    ext w
    by_cases hw : w ∈ E <;> simp [hw]
  unfold mass test temperedCost
  rw [hi]
  rfl

/-- No local type can outrank the whole parameter region. -/
theorem global_le (h : HasLLCExponentsOn (priorMeasure M.density univ)
    (B.W ∩ E) B.excess l m) : M.lam < l ∨ M.lam = l ∧ m ≤ M.mult := by
  by_contra! hn
  have ho : llcScale l m =O[𝓝[>] (0 : ℝ)] llcScale M.lam M.mult := by
    refine h.2.trans ((IsBigO.of_norm_le ?_).trans M.law.1)
    intro ε
    rw [Real.norm_of_nonneg (sublevelVol_nonneg _ _ _ _)]
    exact sublevelVol_mono_set inter_subset_left M.finite _ _
  refine not_isBigO_llcScale ?_ ho
  rcases hn.1.lt_or_eq with h'|h'
  · exact .inl h'
  exact .inr ⟨h',hn.2 h'.symm⟩

variable [IsProbabilityMeasure q] [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {b t : ℕ × Ω → ℝ}

/-- An exact criterion for one local contribution to disappear.
No deterministic time change or temperature limit is needed. -/
theorem vanishes (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) :
    Tendsto (fun x => N.value (b x) Xs x / M.value (b x) Xs x)
      (inProbability P) (𝓝 0) ↔ M.lam < N.lam ∨ M.lam = N.lam ∧ N.mult < M.mult := by
  obtain ⟨hM,he⟩ := M.expansion hiid hw
  obtain ⟨hN,hf⟩ := N.expansion hiid hw
  let F := fun x => N.value (b x) Xs x / M.value (b x) Xs x
  have hd : (fun x => -log (F x)) =ᶠ[inProbability P] fun x =>
      (N.penalty (t x) - M.penalty (t x)) + (N.error (b x) (t x) Xs x -
        M.error (b x) (t x) Xs x) := by
    filter_upwards [hM,hN] with x hm hn
    unfold F
    rw [log_div hn.ne' hm.ne']
    unfold error energy freeEnergy value
    ring
  let p : Profile := ⟨0,M.lam,M.mult - 1⟩
  let s : Profile := ⟨0,N.lam,N.mult - 1⟩
  have hg : p.Ahead s ↔ M.lam < N.lam ∨ M.lam = N.lam ∧ N.mult < M.mult := by
    simp [Profile.Ahead,p,s]
  have ht' : Tendsto (fun x => -log (F x)) (inProbability P) atTop ↔ p.Ahead s := by
    rw [tendsto_congr' hd,(hf.sub he).perturb]
    constructor
    · intro h
      rcases p.trichotomy s with ha|ha|ha
      · exact ha
      · obtain ⟨x,hx⟩ := (h.eventually_gt_atTop 0).exists
        change 0 < N.penalty _ - M.penalty _ at hx
        simp only [penalty,show M.lam = N.lam from congrArg Profile.logCoeff ha,
          show M.mult - 1 = N.mult - 1 from congrArg Profile.logLogCoeff ha] at hx
        linarith
      have hb : Tendsto (fun x => M.penalty (t x) - N.penalty (t x))
          (inProbability P) atTop := by
        simpa [Function.comp_def,p,s,Profile.realScore,penalty] using ha.realGap.comp ht
      obtain ⟨x,hx,hx'⟩ := ((h.eventually_gt_atTop 0).and (hb.eventually_gt_atTop 0)).exists
      linarith
    intro ha
    simpa [Function.comp_def,p,s,Profile.realScore,penalty] using ha.realGap.comp ht
  rw [← hg,← ht']
  have hp : ∀ᶠ x in inProbability P, 0 < F x :=
    (hN.and hM).mono fun x hx => div_pos hx.1 hx.2
  constructor
  · intro h
    exact tendsto_neg_atBot_atTop.comp (tendsto_log_nhdsGT_zero.comp
      (tendsto_nhdsWithin_iff.mpr ⟨h,hp⟩))
  intro h
  refine (tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp h)).congr' ?_
  filter_upwards [hp] with x hx
  exact (congrArg exp (neg_neg (log (F x)))).trans (exp_log hx)

/-- The exact orders of both powers, including the inverse-log
penalty in a pure multiplicity contest. -/
theorem mass_rate (hiid : IsIIDSample q Xs P) {s : ℕ → ℝ}
    (hw : Window P b (fun x => s x.1)) (ht : ∀ᶠ n in atTop, 1 < s n)
    (hE : MeasurableSet E)
    (h : HasLLCExponentsOn (priorMeasure M.density univ) (B.W ∩ E) B.excess l m) :
    HasRateInProbability P (fun n ω => M.mass E b Xs (n,ω))
      (fun n => s n ^ (M.lam - l) * log (s n) ^ (m - M.mult)) := by
  simp_rw [M.mass_eq hE h]
  refine ((M.restrict hE h).ratio_rate M hiid hw).of_comparable one_pos one_pos ?_
  filter_upwards [ht] with n hn
  rw [one_mul,Real.rpow_def_of_pos (one_pos.trans hn),Real.rpow_def_of_pos (log_pos hn),
    ← exp_add]
  refine le_antisymm_iff.mp (congrArg exp ?_)
  simp only [penalty,restrict]
  ring

theorem mass_zero_iff (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) (hE : MeasurableSet E)
    (h : HasLLCExponentsOn (priorMeasure M.density univ) (B.W ∩ E) B.excess l m) :
    Tendsto (M.mass E b Xs) (inProbability P) (𝓝 0) ↔
      M.lam < l ∨ M.lam = l ∧ m < M.mult := by
  rw [funext (M.mass_eq hE h b Xs)]
  exact M.vanishes _ hiid hw ht

/-- The rate and vanishing criterion hold on all sufficiently small
closed balls, with no assumptions about a local prior or local loss
away from the given neighborhood. -/
theorem local_mass (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) {w}
    (h : HasLLCExponentsAt M.prior B.excess w l m) :
    ∀ᶠ δ in 𝓝[>] (0 : ℝ),
      Tendsto (M.mass (closedBall w δ) b Xs) (inProbability P) (𝓝 0) ↔
        M.lam < l ∨ M.lam = l ∧ m < M.mult := by
  filter_upwards [M.balls h] with δ hδ using M.mass_zero_iff hiid hw ht measurableSet_closedBall hδ

/-- Weighting by the excess loss always raises the learning
coefficient by one when the latter is positive. -/
def byLoss (hl : 0 < M.lam) : B.Modification where
  density := B.excess * M.density
  integrable := IntegrableOn.continuousOn_mul B.standing.conditionI.continuousOn_K
    M.integrable B.standing.compact
  nonneg := by
    filter_upwards [ae_restrict_mem B.standing.compact.measurableSet,M.nonneg] with w hw hp
    exact mul_nonneg (B.standing.rfv.excessLoss_nonneg w hw) hp
  support := M.support.mono fun w hw he => by simp [hw he]
  lam := M.lam + 1
  mult := M.mult
  law := by
    have hw := B.standing.compact.measurableSet
    have he : (weightedPrior (priorMeasure M.density univ) B.excess).restrict B.W =
        (priorMeasure (B.excess * M.density) univ).restrict B.W := by
      rw [weightedPrior,priorMeasure,priorMeasure,Measure.restrict_univ,
        restrict_withDensity hw,restrict_withDensity hw,restrict_withDensity hw,
        ← withDensity_mul₀ M.integrable.aemeasurable.ennreal_ofReal
          B.excess_measurable.aemeasurable.ennreal_ofReal]
      apply withDensity_congr_ae
      filter_upwards [ae_restrict_mem hw] with w h
      simp only [Pi.mul_apply]
      rw [ENNReal.ofReal_mul (B.standing.rfv.excessLoss_nonneg w h),mul_comm]
    have hv : sublevelVol (weightedPrior (priorMeasure M.density univ) B.excess) B.W B.excess =
        sublevelVol (priorMeasure (B.excess * M.density) univ) B.W B.excess := by
      funext ε
      rw [sublevelVol,sublevelVol,inter_comm,← Measure.restrict_apply' hw,he,
        Measure.restrict_apply' hw,inter_comm]
    rw [HasLLCExponentsOn,← hv]
    exact weightedPrior_loss M.law hl hw M.finite B.excess_measurable
      B.standing.rfv.excessLoss_nonneg

theorem loss_zero (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) (hl : 0 < M.lam) :
    Tendsto (M.test B.excess b Xs) (inProbability P) (𝓝 0) :=
  (M.vanishes (M.byLoss hl) hiid hw ht).mpr (.inl (lt_add_one M.lam))

/-- Reweight the prior by the normalized empirical kernel. -/
def post (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    Measure (Fin B.d → ℝ) :=
  weightedPrior M.prior fun w =>
    exp (-(x.1 * b x * empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w)) /
      M.normalized (b x) Xs x

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem post_ac (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    M.post b Xs x ≪ M.prior := withDensity_absolutelyContinuous _ _

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem test_integral {x : ℕ × Ω} (hv : B.Valid Xs x) (hp : 0 < M.value (b x) Xs x)
    (g : (Fin B.d → ℝ) → ℝ) :
    M.test g b Xs x = ∫ w, g w ∂M.post b Xs x := by
  let Z := M.normalized (b x) Xs x
  let F := fun w => exp (-(x.1 * b x * empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w))
  have hw := B.standing.compact.measurableSet
  have he := evidence_eq_exp_mul_normalizedEvidence hw hv.pos B.standing.mem
  have hz : 0 < Z := by
    rw [value,he] at hp
    exact pos_of_mul_pos_right hp (exp_pos _).le
  have hm : AEMeasurable (fun w => F w / Z) M.prior := by
    rw [← Measure.restrict_eq_self_of_ae_mem M.prior_ae]
    exact ((continuous_exp.comp_continuousOn
      (continuousOn_const.mul hv.cont).neg).div_const Z).aemeasurable hw
  rw [test,temperedCost,he,he,mul_div_mul_left _ _ (exp_pos _).ne',post,weightedPrior,
    integral_withDensity_eq_integral_toReal_smul₀ hm.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),prior,priorMeasure,
    Measure.restrict_univ,restrict_withDensity hw,
    integral_withDensity_eq_integral_toReal_smul₀ M.integrable.aemeasurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  change (∫ w in B.W, F w * (g * M.density) w) / Z = _
  rw [← integral_div]
  refine integral_congr_ae ?_
  filter_upwards [M.nonneg] with w hw
  simp only [smul_eq_mul,Pi.mul_apply,ENNReal.toReal_ofReal hw,
    ENNReal.toReal_ofReal (div_pos (show 0 < F w from exp_pos _) hz).le]
  ring

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem probability {x : ℕ × Ω} (hv : B.Valid Xs x)
    (hp : 0 < M.value (b x) Xs x) : IsProbabilityMeasure (M.post b Xs x) := by
  constructor
  rw [← ENNReal.toReal_eq_one_iff,← measureReal_def,← integral_indicator_one MeasurableSet.univ,
    ← M.test_integral hv hp,indicator_univ,test,temperedCost,one_mul]
  exact div_self hp.ne'

/-- All costs and sets evaluated on one common event. -/
theorem posterior_event (hiid : IsIIDSample q Xs P) (hw : Window P b t) :
    ∀ᶠ x in inProbability P, IsProbabilityMeasure (M.post b Xs x) ∧
      (∀ g, M.test g b Xs x = ∫ w, g w ∂M.post b Xs x) ∧
      (∀ E, MeasurableSet E → M.mass E b Xs x = (M.post b Xs x).real E) := by
  have hv : ∀ᶠ x in inProbability P, B.Valid Xs x :=
    eventually_of_ae (Eventually.of_forall fun n => (B.ae_valid hiid).mono fun _ h => h n)
  filter_upwards [(M.expansion hiid hw).1,hv] with x hx hv
  have ht := M.test_integral hv hx
  exact ⟨M.probability hv hx,ht,fun E he => (ht _).trans (integral_indicator_one he)⟩

/-- Supported optima whose local volume scale equals the global one.
Defined without reference to charts. -/
def peak := {w | HasLLCExponentsAt M.prior B.excess w M.lam M.mult}

/-- The local hypothesis needed for a general prior. This will hold
automatically for every marked family and every Watanabe basin. -/
structure Classified : Prop where
  positive : 0 < M.lam
  localize : ∀ w ∈ M.prior.support, B.excess w = 0 →
    ∃ l m, HasLLCExponentsAt M.prior B.excess w l m

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem peak_support : M.peak ⊆ M.prior.support := by
  intro w hw
  rw [Measure.mem_support_iff_forall]
  exact fun _ he => (MarkedAtlas.Family.nearby hw he one_pos).trans_le
    (measure_mono inter_subset_left)

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem peak_subset : M.peak ⊆ B.W := M.peak_support.trans M.support_subset

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem post_ae (b : ℕ × Ω → ℝ) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    ∀ᵐ w ∂M.post b Xs x, w ∈ B.W := (M.post_ac b Xs x).ae_le M.prior_ae

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] in
theorem integrable_test {g : (Fin B.d → ℝ) → ℝ} (hg : ContinuousOn g B.W) (x : ℕ × Ω)
    [IsFiniteMeasure (M.post b Xs x)] : Integrable g (M.post b Xs x) := by
  rw [← Measure.restrict_eq_self_of_ae_mem (M.post_ae b Xs x)]
  exact hg.integrableOn_compact B.standing.compact

/-- A vanishing nonnegative continuous test excludes any measurable
region where it is bounded below. -/
theorem exclude (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    {g : (Fin B.d → ℝ) → ℝ} (hg : ContinuousOn g B.W) (hn : ∀ w ∈ B.W, 0 ≤ g w)
    (ht : Tendsto (M.test g b Xs) (inProbability P) (𝓝 0))
    (he : MeasurableSet E) {c : ℝ} (hc : 0 < c) (hl : ∀ w ∈ B.W, w ∈ E → c ≤ g w) :
    Tendsto (M.mass E b Xs) (inProbability P) (𝓝 0) := by
  have hu : Tendsto (fun x => M.test g b Xs x / c) (inProbability P) (𝓝 0) := by
    simpa using ht.div_const c
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [M.posterior_event hiid hw] with x hx
    exact measureReal_nonneg.trans_eq (hx.2.2 E he).symm
  filter_upwards [M.posterior_event hiid hw] with x hx
  let := hx.1
  rw [mass,hx.2.1,hx.2.1,le_div_iff₀' hc,← integral_const_mul]
  refine integral_mono_ae (((integrable_const (1 : ℝ)).indicator he).const_mul _)
    (M.integrable_test hg x) ?_
  filter_upwards [M.post_ae b Xs x] with w h
  by_cases hw : w ∈ E
  · simp only [indicator_of_mem hw,Pi.one_apply,mul_one]
    exact hl _ h hw
  simp [hw,hn _ h]

/-- Every other point has a neighborhood of vanishing mass. -/
theorem negligible (hc : M.Classified) (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) {w : Fin B.d → ℝ} (hn : w ∉ M.peak) :
    ∃ E ∈ 𝓝 w, MeasurableSet E ∧ Tendsto (M.mass E b Xs) (inProbability P) (𝓝 0) := by
  by_cases hs : w ∈ M.prior.support
  · have hW := M.support_subset hs
    rcases (show 0 ≤ B.excess w from B.standing.rfv.excessLoss_nonneg w hW).eq_or_lt with h|h
    · obtain ⟨l,m,hm⟩ := hc.localize _ hs h.symm
      obtain ⟨δ,hδ,hl,hd⟩ := ((show ∀ᶠ δ : ℝ in 𝓝[>] 0, 0 < δ from
        self_mem_nhdsWithin).and ((M.balls hm).and (M.local_mass hiid hw ht hm))).exists
      refine ⟨closedBall w δ,closedBall_mem_nhds w hδ,measurableSet_closedBall,hd.mpr ?_⟩
      rcases M.global_le hl with h'|⟨h',h''⟩
      · exact .inl h'
      refine .inr ⟨h',h''.lt_of_ne fun he => hn ?_⟩
      subst l m
      exact hm
    have hK : ContinuousWithinAt B.excess B.W w := B.standing.conditionI.continuousOn_K w hW
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp
      (hK.preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self h)))
    exact ⟨ball w δ,ball_mem_nhds w hδ,measurableSet_ball,
      M.exclude hiid hw B.standing.conditionI.continuousOn_K B.standing.rfv.excessLoss_nonneg
        (M.loss_zero hiid hw ht hc.positive) measurableSet_ball (half_pos h)
        fun _ h₁ h₂ => (show B.excess w / 2 < _ from hb ⟨h₂,h₁⟩).le⟩
  obtain ⟨U,hu,h⟩ := Measure.notMem_support_iff_exists.mp hs
  obtain ⟨δ,hδ,hi⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨ball w δ,ball_mem_nhds _ hδ,measurableSet_ball,tendsto_const_nhds.congr' ?_⟩
  filter_upwards [M.posterior_event hiid hw] with x hx
  rw [hx.2.2 _ measurableSet_ball,measureReal_def,(M.post_ac b Xs x) (measure_mono_null hi h),
    ENNReal.toReal_zero]

/-- Simultaneous exclusion of any compact set disjoint from the
leading local type. The finite subcover depends on the set, not on
the sample or the temperature sequence. -/
theorem compact_zero (hc : M.Classified) (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) (he : IsCompact E) (hd : Disjoint E M.peak) :
    Tendsto (M.mass E b Xs) (inProbability P) (𝓝 0) := by
  have hl (w) (h : w ∈ E) := M.negligible hc hiid hw ht (disjoint_left.mp hd h)
  choose U hU hm hu using hl
  obtain ⟨s,hs⟩ := he.elim_nhds_subcover' U hU
  let V (w : E) := U w w.2
  have ha : Tendsto (fun x => ∑ w ∈ s, M.mass (V w) b Xs x) (inProbability P) (𝓝 0) := by
    simpa only [Finset.sum_const_zero] using tendsto_finsetSum (f := fun w => M.mass (V w) b Xs)
      (a := fun _ => (0 : ℝ)) s (fun w _ => hu _ w.2)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ha ?_ ?_
  · filter_upwards [M.posterior_event hiid hw] with x hx
    exact measureReal_nonneg.trans_eq (hx.2.2 E he.measurableSet).symm
  filter_upwards [M.posterior_event hiid hw] with x hx
  let := hx.1
  rw [hx.2.2 E he.measurableSet]
  exact (measureReal_mono hs (measure_ne_top _ _)).trans
    ((measureReal_biUnion_finset_le s V).trans_eq
    (Finset.sum_congr rfl fun w _ => (hx.2.2 _ (hm _ w.2)).symm))

/-- A point is in the leading locus precisely when none of its
neighborhoods has vanishing posterior mass. -/
theorem peak_iff (hc : M.Classified) (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) {w} :
    w ∈ M.peak ↔ ∀ E ∈ 𝓝 w, MeasurableSet E →
      ¬ Tendsto (M.mass E b Xs) (inProbability P) (𝓝 0) := by
  constructor
  · intro h E hn he hz
    obtain ⟨ρ,hρ,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp hn
    obtain ⟨δ,hδ,hd⟩ := ((show ∀ᶠ δ in 𝓝[>] (0 : ℝ), δ ∈ Ioc 0 ρ from
      Ioc_mem_nhdsGT hρ).and (M.local_mass hiid hw ht h)).exists
    suffices Tendsto (M.mass (closedBall w δ) b Xs) (inProbability P) (𝓝 0) by
      simpa using hd.mp this
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hz ?_ ?_
    · filter_upwards [M.posterior_event hiid hw] with x hx
      exact measureReal_nonneg.trans_eq (hx.2.2 _ measurableSet_closedBall).symm
    filter_upwards [M.posterior_event hiid hw] with x hx
    let := hx.1
    rw [hx.2.2 _ measurableSet_closedBall,hx.2.2 _ he]
    exact measureReal_mono ((closedBall_subset_closedBall hδ.2).trans hi) (measure_ne_top _ _)
  intro h
  by_contra hn
  obtain ⟨E,he,hm,hz⟩ := M.negligible hc hiid hw ht hn
  exact h _ he hm hz

/-- Intrinsic vanishing criterion for **any** continuous nonnegative
cost. Neither analyticity nor a power law is required of the cost. -/
theorem test_zero_iff (hc : M.Classified) (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) {g : (Fin B.d → ℝ) → ℝ} (hg : ContinuousOn g B.W)
    (hn : ∀ w ∈ B.W, 0 ≤ g w) :
    Tendsto (M.test g b Xs) (inProbability P) (𝓝 0) ↔ ∀ w ∈ M.peak, g w = 0 := by
  constructor
  · intro h w hw'
    have hW := M.peak_subset hw'
    refine le_antisymm ?_ (hn _ hW)
    by_contra! hp
    obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhdsWithin_iff.mp
      ((hg w hW).preimage_mem_nhdsWithin (Ioi_mem_nhds (half_lt_self hp)))
    exact (M.peak_iff hc hiid hw ht).mp hw' _ (ball_mem_nhds w hδ) measurableSet_ball
      (M.exclude hiid hw hg hn h measurableSet_ball (half_pos hp)
        fun y hy hh => (show g w / 2 < g y from hb ⟨hh,hy⟩).le)
  intro h
  obtain ⟨C,hC⟩ := B.standing.compact.exists_bound_of_continuousOn hg
  refine tendsto_order.mpr ⟨fun c h' => ?_,fun ε hε => ?_⟩
  · filter_upwards [M.posterior_event hiid hw] with x hx
    rw [hx.2.1]
    exact h'.trans_le (integral_nonneg_of_ae ((M.post_ae b Xs x).mono fun w hw => hn w hw))
  let H := B.W ∩ g ⁻¹' Ici (ε / 2)
  have hk : IsCompact H := B.standing.compact.of_isClosed_subset
    (hg.preimage_isClosed_of_isClosed B.standing.compact.isClosed isClosed_Ici) inter_subset_left
  have hd : Disjoint H M.peak := by
    apply disjoint_left.mpr
    intro w hw' hp
    exact (half_pos hε).not_ge (le_trans hw'.2 (h w hp).le)
  have hz : Tendsto (fun x => ε / 2 + C * M.mass H b Xs x)
      (inProbability P) (𝓝 (ε / 2)) := by
    simpa using ((M.compact_zero hc hiid hw ht hk hd).const_mul C).const_add (ε / 2)
  filter_upwards [hz.eventually (gt_mem_nhds (half_lt_self hε)),M.posterior_event hiid hw]
    with x hx h'
  let := h'.1
  refine lt_of_le_of_lt ?_ hx
  rw [h'.2.1,mass,h'.2.1]
  have hi : Integrable (H.indicator (1 : (Fin B.d → ℝ) → ℝ)) (M.post b Xs x) :=
    (integrable_const (1 : ℝ)).indicator hk.measurableSet
  have hb : ε / 2 = ∫ _w, ε / 2 ∂M.post b Xs x := by simp
  conv_rhs => lhs; rw [hb]
  rw [← integral_const_mul,← integral_add (integrable_const (ε / 2)) (hi.const_mul C)]
  refine integral_mono_ae (M.integrable_test hg x) ((integrable_const _).add (hi.const_mul _)) ?_
  filter_upwards [M.post_ae b Xs x] with w hw
  by_cases hh : w ∈ H
  · simp only [indicator_of_mem hh,Pi.one_apply,mul_one]
    exact ((le_abs_self _).trans (hC w hw)).trans (le_add_of_nonneg_left (half_pos hε).le)
  simp only [indicator_of_notMem hh,mul_zero,add_zero]
  exact le_of_not_ge fun h' => hh ⟨hw,h'⟩

/-- The leading locus is itself compact and nonempty and consists
of population minimizers. Use a canonical iid experiment to detect
it from small neighborhoods. -/
theorem peak_geometry (hc : M.Classified) :
    IsCompact M.peak ∧ M.peak.Nonempty ∧ ∀ w ∈ M.peak, B.excess w = 0 := by
  have hiid := Stream.iid q
  have hw : Window (Stream.law q) (fun _ => 1) (fun x => (x.1 : ℝ)) := Window.const one_pos
  have ht : Tendsto (fun x => (x.1 : ℝ)) (inProbability (Stream.law q)) atTop :=
    tendsto_natCast_atTop_atTop.comp horizon
  refine ⟨B.standing.compact.of_isClosed_subset ?_ M.peak_subset,?_,
    (M.test_zero_iff hc hiid hw ht B.standing.conditionI.continuousOn_K
      B.standing.rfv.excessLoss_nonneg).mp (M.loss_zero hiid hw ht hc.positive)⟩
  · rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
    intro w hn
    obtain ⟨E,he,hm,hz⟩ := M.negligible hc hiid hw ht hn
    refine mem_of_superset (interior_mem_nhds.mpr he) ?_
    exact fun _ h hp => (M.peak_iff hc hiid hw ht).mp hp E (mem_interior_iff_mem_nhds.mp h) hm hz
  by_contra hn
  have hz := (M.test_zero_iff hc hiid hw ht (g := fun _ => 1) continuousOn_const
    (fun _ _ => zero_le_one)).mpr fun w hp => (hn ⟨w,hp⟩).elim
  have ho : Tendsto (M.test (fun _ => 1) (fun _ => 1) Stream.obs)
      (inProbability (Stream.law q)) (𝓝 1) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [M.posterior_event hiid hw] with x hx
    let := hx.1
    rw [hx.2.1]
    simp
  exact zero_ne_one (tendsto_nhds_unique hz ho)

/-- Every open neighborhood of the leading locus attracts all posterior mass. -/
theorem concentrates (hc : M.Classified) (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) (he : IsOpen E) (hp : M.peak ⊆ E) :
    Tendsto (M.mass E b Xs) (inProbability P) (𝓝 1) := by
  have hK := B.standing.compact.diff he
  have hd : Disjoint (B.W \ E) M.peak := disjoint_left.mpr fun _ h h' => h.2 (hp h')
  have hv := M.compact_zero hc hiid hw ht hK hd
  have h' : Tendsto (fun x => 1 - M.mass (B.W \ E) b Xs x) (inProbability P) (𝓝 1) := by
    simpa using hv.const_sub 1
  refine h'.congr' ?_
  filter_upwards [M.posterior_event hiid hw] with x hx
  let := hx.1
  have he' : (B.W \ E : Set _) =ᵐ[M.post b Xs x] Eᶜ := by
    filter_upwards [M.post_ae b Xs x] with w hw'
    simp [hw']
  rw [hx.2.2 _ hK.measurableSet,hx.2.2 _ he.measurableSet,measureReal_congr he',
    measureReal_compl he.measurableSet,probReal_univ]
  ring

/-- A full Watanabe basin always has the required local laws. -/
theorem classified (B : Basin q) : (original B).Classified where
  positive := B.positive_type.1
  localize w hs hk := by
    obtain ⟨l,m,h⟩ := (B.local_type_iff w).mpr ⟨hs,hk⟩
    exact ⟨l,m,(hasLocalSingularityType_iff B.standing.compact.measurableSet
      (fun _ h => B.prior.nonneg h)
      (B.prior.continuousOn.aemeasurable B.standing.compact.measurableSet)).mp h⟩

/-- Exact minimal closed set attracting all empirical posterior mass. -/
theorem minimal (hc : M.Classified) (hiid : IsIIDSample q Xs P) (hw : Window P b t)
    (ht : Tendsto t (inProbability P) atTop) (he : IsClosed E) :
    (∀ U, IsOpen U → E ⊆ U → Tendsto (M.mass U b Xs) (inProbability P) (𝓝 1)) ↔ M.peak ⊆ E := by
  refine ⟨fun h w hp => ?_,fun h _ ho hs => M.concentrates hc hiid hw ht ho (h.trans hs)⟩
  by_contra hn
  obtain ⟨δ,hδ,hi⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (he.isOpen_compl.mem_nhds hn)
  have hh := h _ isClosed_closedBall.isOpen_compl (show E ⊆ (closedBall w δ)ᶜ from
    fun _ hx hy => hi hy hx)
  apply (M.peak_iff hc hiid hw ht).mp hp _ (closedBall_mem_nhds w hδ) measurableSet_closedBall
  have hz : Tendsto (fun x => 1 - M.mass (closedBall w δ)ᶜ b Xs x)
      (inProbability P) (𝓝 0) := by simpa using hh.const_sub 1
  refine hz.congr' ?_
  filter_upwards [M.posterior_event hiid hw] with x hx
  let := hx.1
  rw [hx.2.2 _ measurableSet_closedBall.compl,hx.2.2 _ measurableSet_closedBall,
    measureReal_compl measurableSet_closedBall,probReal_univ]
  ring

end Rati.SLT.Phase.Basin.Modification

namespace Rati.SLT.Phase.Basin.MarkedAtlas.Family

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {B : Basin q} {J : Type*} [Fintype J] {u : J → (Fin B.d → ℝ) → ℝ}
  (A : Family B u) (r : J → ℝ)

/-- The same automatic classification holds for nonsmooth real
powers, including when the maximizing set changes. -/
theorem classified (hr : 0 ≤ r) : (A.reweight r hr).Classified where
  positive := A.lam_pos r hr
  localize w hs hk := by
    obtain ⟨l,_,m,_,h⟩ := A.local_type r hr ((A.supported r hr).support_mono hs) hk
    exact ⟨l,m,(A.type_iff r hr).mp h⟩

end Rati.SLT.Phase.Basin.MarkedAtlas.Family

namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω] {q : Measure X}
  [IsProbabilityMeasure q] (B : Basin q) {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {b t : ℕ × Ω → ℝ}

/-- Direct Watanabe form. The deterministic region on the right is
defined solely in terms of small-ball volume exponents. -/
theorem intrinsic_zero_iff (hiid : IsIIDSample q Xs P) (hw : Modification.Window P b t)
    (ht : Tendsto t (inProbability P) atTop) {g : (Fin B.d → ℝ) → ℝ} (hg : ContinuousOn g B.W)
    (hn : ∀ w ∈ B.W, 0 ≤ g w) :
    TendstoInMeasure P (fun n ω => temperedCost B.p B.W B.φ g (b (n,ω)) Xs n ω)
      atTop (fun _ => 0) ↔
    ∀ w, HasLocalSingularityType B.excess B.φ B.W w B.lam B.m → g w = 0 := by
  refine tendsto_inProbability_iff.symm.trans
    (((Modification.original B).test_zero_iff (Modification.classified B)
      hiid hw ht hg hn).trans ?_)
  exact forall_congr' fun w => imp_congr (hasLocalSingularityType_iff
    B.standing.compact.measurableSet (fun _ h => B.prior.nonneg h)
    (B.prior.continuousOn.aemeasurable B.standing.compact.measurableSet)).symm Iff.rfl

end Rati.SLT.Phase.Basin
