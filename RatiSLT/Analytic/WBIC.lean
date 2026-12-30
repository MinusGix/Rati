/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Tempering
import Mathlib.Probability.Moments.MGFAnalytic

/-!
# Learning the RLCT from the empirical Gibbs posterior

[Watanabe, *A Widely Applicable Bayesian Information Criterion*,
JMLR 14 (2013), Theorems 3–4 and Corollaries 2–3.]

We compute the derivative of the log partition function under
the restricted prior. Its curvature gives both the finite-sample
optimal temperature and a way to recover the limiting derivative
from ratios of partition functions. No differentiation through a
limit in probability is needed.

At β = a / log n we obtain the leading term of WBIC and of the
optimal temperature, and consistency of the estimator in (22).
The Gaussian fluctuation in Theorem 4 is outside these conclusions.
-/

noncomputable section

namespace Rati.SLT.Phase.Basin

open Set Filter MeasureTheory ProbabilityTheory Real Topology SingularLearningTheory
open scoped ENNReal

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} {Xs : ℕ → Ω → X}
  {x : ℕ × Ω} {β : ℝ} (B : Basin q)

/-- Total Gibbs training error relative to the empirical reference. -/
def training (Xs : ℕ → Ω → X) (x : ℕ × Ω) (β : ℝ) :=
  x.1 * gibbsTrainingError B.p B.w₀ B.W B.φ β Xs x.1 x.2

/-- Posterior mean of the total negative log likelihood. At β = 1 / log n
this is WBIC. The reference cancels, see `Valid.wbic_integral`. -/
def wbic (Xs : ℕ → Ω → X) (x : ℕ × Ω) (β : ℝ) :=
  x.1 * B.fit Xs x + B.training Xs x β

/-- Random variable on parameter space whose exponential tilt gives
the posterior. The prior need not be normalized. -/
def statistic (Xs : ℕ → Ω → X) (x : ℕ × Ω) (w : Fin B.d → ℝ) :=
  -((x.1 : ℝ) * empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w)

def Varies (Xs : ℕ → Ω → X) (x : ℕ × Ω) : Prop :=
  ¬ ∃ c : ℝ, B.statistic Xs x =ᵐ[priorMeasure B.φ B.W] fun _ => c

/-- Partition function at the prior, for removing the arbitrary
component weight when comparing WBIC with the free energy. -/
def mass := ∫ w in B.W, B.φ w

theorem prior_integrable : IntegrableOn B.φ B.W :=
  B.prior.continuousOn.integrableOn_compact B.standing.compact

theorem prior_nonzero : priorMeasure B.φ B.W ≠ 0 :=
  BayesGibbs.restricted_prior_ne_zero_of_sublevel_pos B.zeroSet.sublevel_mass

theorem integrable_prior {f : (Fin B.d → ℝ) → ℝ} (hf : ContinuousOn f B.W) :
    Integrable f (priorMeasure B.φ B.W) := by
  rw [priorMeasure, integrable_withDensity_iff_integrable_smul₀'
    B.prior_integrable.aemeasurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine ((B.prior.continuousOn.mul hf).integrableOn_compact B.standing.compact).congr ?_
  filter_upwards [ae_restrict_mem B.standing.compact.measurableSet] with w hw
  simp only [Pi.mul_apply, smul_eq_mul, ENNReal.toReal_ofReal (B.prior.nonneg hw)]

theorem measurable_loss (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    Measurable (empiricalExcessLoss B.p B.w₀ Xs x.1 x.2) := by
  refine (Finset.measurable_fun_sum (Finset.range x.1)
    (f := fun i w => logDensityRatio B.p B.w₀ (Xs i x.2) w) fun i _ => ?_).div_const _
  exact (measurable_uncurry_logDensityRatio B.standing.measurable B.w₀).comp
    (measurable_const.prodMk measurable_id)

theorem mgf_relative (Xs : ℕ → Ω → X) (x : ℕ × Ω) (β : ℝ) :
    mgf (B.statistic Xs x) (priorMeasure B.φ B.W) β = B.relative β Xs x := by
  have he (w) : β * B.statistic Xs x w =
      -(x.1 * β * empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w) := by unfold statistic; ring
  simp only [mgf, he]
  exact BayesGibbs.integral_exp_restricted_prior B.standing.compact.measurableSet
    (fun _ => B.prior.nonneg) B.prior_integrable _

theorem cgf_relative (Xs : ℕ → Ω → X) (x : ℕ × Ω) :
    cgf (B.statistic Xs x) (priorMeasure B.φ B.W) = fun a => log (B.relative a Xs x) :=
  funext fun a => congrArg log (B.mgf_relative Xs x a)

theorem tilt (Xs : ℕ → Ω → X) (x : ℕ × Ω) (β : ℝ) :
    posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2 =
      Measure.expMeasure (priorMeasure B.φ B.W) (fun w =>
        x.1 * β * empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w) :=
  BayesGibbs.weighted_posterior_eq_expMeasure B.standing.compact.measurableSet
    (fun _ => B.prior.nonneg) B.prior_integrable _

theorem relative_zero (Xs : ℕ → Ω → X) (x : ℕ × Ω) : B.relative 0 Xs x = B.mass := by
  simp [relative, normalizedEvidence, mass]

variable {B}

namespace Valid

theorem integrable (h : B.Valid Xs x) (β : ℝ) :
    Integrable (fun w => exp (β * B.statistic Xs x w)) (priorMeasure B.φ B.W) :=
  B.integrable_prior (continuous_exp.comp_continuousOn <|
    continuousOn_const.mul (continuousOn_const.mul h.cont).neg)

theorem interior (h : B.Valid Xs x) (β : ℝ) :
    β ∈ _root_.interior (integrableExpSet (B.statistic Xs x) (priorMeasure B.φ B.W)) :=
  mem_interior_iff_mem_nhds.mpr (Eventually.of_forall fun a => h.integrable a)

theorem positive (h : B.Valid Xs x) (β : ℝ) : 0 < B.relative β Xs x :=
  B.mgf_relative Xs x β ▸ mgf_pos' B.prior_nonzero (h.integrable β)

theorem analytic (h : B.Valid Xs x) (β : ℝ) :
    AnalyticAt ℝ (fun a => log (B.relative a Xs x)) β := by
  simpa only [B.cgf_relative] using analyticAt_cgf (h.interior β)

/-- The derivative is exactly the empirical Gibbs training error
(up to sign and the extensive factor). -/
theorem deriv_log (h : B.Valid Xs x) (β : ℝ) :
    deriv (fun a => log (B.relative a Xs x)) β = -B.training Xs x β := by
  have hm := (B.measurable_loss Xs x).const_mul (x.1 * β)
  have hd := deriv_cgf (h.interior β)
  rw [B.cgf_relative] at hd
  rw [hd, training, gibbsTrainingError, B.tilt, integral_expMeasure_eq_ratio _ hm]
  have he (w) : β * B.statistic Xs x w =
      -(x.1 * β * empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w) := by unfold statistic; ring
  simp only [mgf, he, ← mul_div_assoc, ← neg_div, ← integral_const_mul, ← integral_neg]
  congr 1
  refine integral_congr_ae (Eventually.of_forall fun w => ?_)
  unfold statistic
  ring

theorem slope (h : B.Valid Xs x) {a b : ℝ} (hab : a < b) :
    ∃ c ∈ Ioo a b, -B.training Xs x c =
      (log (B.relative b Xs x) - log (B.relative a Xs x)) / (b - a) := by
  have hd : Differentiable ℝ (fun a => log (B.relative a Xs x)) :=
    fun a => (h.analytic a).differentiableAt
  obtain ⟨c, hc, h'⟩ := exists_deriv_eq_slope _ hab hd.continuous.continuousOn hd.differentiableOn
  exact ⟨c, hc, (h.deriv_log c).symm.trans h'⟩

theorem denominator (h : B.Valid Xs x) (β : ℝ) :
    0 < ∫ w, exp (-(x.1 * β * empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w))
      ∂priorMeasure B.φ B.W := by
  rw [priorMeasure, BayesGibbs.integral_exp_restricted_prior B.standing.compact.measurableSet
    (fun _ => B.prior.nonneg) B.prior_integrable]
  exact h.positive β

theorem probability (h : B.Valid Xs x) (β : ℝ) :
    IsProbabilityMeasure (posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2) := by
  let : IsFiniteMeasure (priorMeasure B.φ B.W) :=
    isFiniteMeasure_withDensity_ofReal B.prior_integrable.hasFiniteIntegral
  rw [B.tilt]
  exact isProbabilityMeasure_expMeasure _ (B.integrable_prior (continuous_exp.comp_continuousOn
    (continuousOn_const.mul h.cont).neg)) (h.denominator β)

theorem posterior_integrable (h : B.Valid Xs x) (β : ℝ) {g : (Fin B.d → ℝ) → ℝ}
    (hg : ContinuousOn g B.W) :
    Integrable g (posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2) := by
  rw [B.tilt]
  exact integrable_expMeasure _ ((B.measurable_loss Xs x).const_mul (x.1 * β))
    (h.denominator β) (B.integrable_prior (hg.mul (continuous_exp.comp_continuousOn
      (continuousOn_const.mul h.cont).neg)))

/-- WBIC can be evaluated without knowing an optimal parameter. -/
theorem wbic_integral (h : B.Valid Xs x) (β : ℝ) :
    B.wbic Xs x β = ∫ w, x.1 * empiricalNegativeLogLikelihood B.p Xs x.1 x.2 w
      ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2 := by
  let := h.probability β
  have he : ∀ᵐ w ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2, w ∈ B.W := by
    rw [B.tilt]
    exact ae_expMeasure_of_ae (ae_withDensity_iff' B.prior_integrable.aemeasurable.ennreal_ofReal
      |>.mpr ((ae_restrict_mem B.standing.compact.measurableSet).mono fun _ hw _ => hw))
  rw [wbic, training, gibbsTrainingError, ← mul_add, integral_const_mul]
  congr 1
  calc
    _ = ∫ w, B.fit Xs x + empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w
        ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2 := by
      rw [integral_add (integrable_const _) (h.posterior_integrable β h.cont)]
      simp
    _ = _ := integral_congr_ae (he.mono fun w hw => by
      dsimp only
      rw [empiricalExcessLoss_eq_sub h.pos B.standing.mem hw, fit]
      ring)

/-- Curvature is the posterior variance of the total loss. Here
the integral is written under the original, unnormalized prior. -/
theorem curvature (h : B.Valid Xs x) (β : ℝ) :
    deriv (deriv (fun a => log (B.relative a Xs x))) β =
    (∫ w, (B.statistic Xs x w - deriv (fun a => log (B.relative a Xs x)) β) ^ 2 *
      exp (β * B.statistic Xs x w) ∂priorMeasure B.φ B.W) /
      mgf (B.statistic Xs x) (priorMeasure B.φ B.W) β := by
  have hd := iteratedDeriv_two_cgf_eq_integral (h.interior β)
  rwa [B.cgf_relative, iteratedDeriv_succ, iteratedDeriv_one] at hd

theorem antitone (h : B.Valid Xs x) : Antitone (B.training Xs x) := by
  have hd : Monotone (deriv (fun a => log (B.relative a Xs x))) :=
    monotone_of_deriv_nonneg (fun a => (h.analytic a).deriv.differentiableAt) fun a => by
      rw [h.curvature]
      exact div_nonneg (integral_nonneg fun _ => by positivity)
        (mgf_pos' B.prior_nonzero (h.integrable a)).le
  intro a b hab
  simpa only [h.deriv_log, neg_le_neg_iff] using hd hab

theorem strictAnti (h : B.Valid Xs x) (hv : B.Varies Xs x) : StrictAnti (B.training Xs x) := by
  have hd : StrictMono (deriv (fun a => log (B.relative a Xs x))) := by
    refine strictMono_of_deriv_pos fun a => ?_
    rw [h.curvature]
    refine div_pos ?_ (mgf_pos' B.prior_nonzero (h.integrable a))
    let c := deriv (fun a => log (B.relative a Xs x)) a
    let g (w) := (B.statistic Xs x w - c) ^ 2 * exp (a * B.statistic Xs x w)
    have hi : Integrable g (priorMeasure B.φ B.W) := by
      have hc : ContinuousOn (B.statistic Xs x) B.W := (continuousOn_const.mul h.cont).neg
      exact B.integrable_prior (((hc.sub continuousOn_const).pow _).mul
        (continuous_exp.comp_continuousOn (continuousOn_const.mul hc)))
    have hn : 0 ≤ᵐ[priorMeasure B.φ B.W] g := Eventually.of_forall fun w =>
      mul_nonneg (sq_nonneg _) (exp_pos _).le
    refine (integral_nonneg_of_ae hn).lt_of_ne (Ne.symm fun he => hv ⟨c, ?_⟩)
    filter_upwards [(integral_eq_zero_iff_of_nonneg_ae hn hi).mp he] with w hw
    simpa [g, sub_eq_zero] using hw
  intro a b hab
  simpa only [h.deriv_log, neg_lt_neg_iff] using hd hab

theorem constant (h : B.Valid Xs x) (hv : ¬B.Varies Xs x) :
    ∀ a b, B.training Xs x a = B.training Xs x b := by
  obtain ⟨c, hc⟩ := not_not.mp hv
  have he (a : ℝ) : -B.training Xs x a = c := by
    let := h.probability a
    have hf : B.statistic Xs x =ᵐ[posteriorMeasure B.p B.w₀ B.W B.φ a Xs x.1 x.2] fun _ => c := by
      rw [B.tilt]
      exact ae_expMeasure_of_ae hc
    have hi := integral_congr_ae hf
    simp only [statistic, integral_neg, integral_const_mul, integral_const,
      probReal_univ, one_smul] at hi
    exact hi
  exact fun a b => neg_injective ((he a).trans (he b).symm)

/-- Finite-sample tangent bound, including both directions of change
of inverse temperature. -/
theorem tangent (h : B.Valid Xs x) (a b : ℝ) :
    (a - b) * B.training Xs x a ≤ log (B.relative b Xs x / B.relative a Xs x) := by
  rw [log_div (h.positive b).ne' (h.positive a).ne']
  rcases lt_trichotomy a b with hab | rfl | hab
  · obtain ⟨c, hc, he⟩ := h.slope hab
    have he' := (eq_div_iff (sub_pos.mpr hab).ne').mp he
    nlinarith [mul_le_mul_of_nonneg_left (h.antitone hc.1.le) (sub_pos.mpr hab).le]
  · simp
  · obtain ⟨c, hc, he⟩ := h.slope hab
    have he' := (eq_div_iff (sub_pos.mpr hab).ne').mp he
    nlinarith [mul_le_mul_of_nonneg_left (h.antitone hc.2.le) (sub_pos.mpr hab).le]

end Valid

/-- Equality with free energy at unit inverse temperature for the
*normalized* prior. The logarithmic correction vanishes for mass one. -/
def Optimal (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (β : ℝ) : Prop :=
  β ∈ Ioo (0 : ℝ) 1 ∧ B.wbic Xs x β = B.energy 1 Xs x + log B.mass

theorem Valid.exists_optimal (h : B.Valid Xs x) : ∃ β, B.Optimal Xs x β := by
  obtain ⟨β, hβ, he⟩ := h.slope zero_lt_one
  rw [B.relative_zero, sub_zero, div_one] at he
  refine ⟨β, hβ, ?_⟩
  rw [wbic, energy, freeEnergy_eq_add_neg_log_normalizedEvidence
    B.standing.compact.measurableSet h.pos B.standing.mem _ _ (h.positive 1), mul_one, fit]
  unfold relative at he
  linarith

/-- [Watanabe 2013, Theorem 3]. Exactly one root iff the total
training loss varies modulo prior-null sets. -/
theorem Valid.unique_iff (h : B.Valid Xs x) : (∃! β, B.Optimal Xs x β) ↔ B.Varies Xs x := by
  constructor
  · rintro ⟨a, ha, hu⟩ hv
    have hh : a/2 ∈ Ioo (0:ℝ) 1 := ⟨half_pos ha.1.1, (half_lt_self ha.1.1).trans ha.1.2⟩
    apply (half_lt_self ha.1.1).ne
    exact hu _ ⟨hh, by rw [wbic, h.constant (not_not.mpr hv) (a/2) a, ← wbic, ha.2]⟩
  · intro hv
    obtain ⟨a, ha⟩ := h.exists_optimal
    refine ⟨a, ha, fun b hb => (h.strictAnti hv).injective ?_⟩
    exact add_left_cancel (hb.2.trans ha.2.symm)

/-- A choice at every valid date, with an arbitrary value on the
null exceptional set. Uniqueness eventually follows from λ > 0. -/
def optimal (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  open Classical in if h : B.Valid Xs x then h.exists_optimal.choose else 0

theorem Valid.optimal_spec (h : B.Valid Xs x) : B.Optimal Xs x (B.optimal Xs x) := by
  rw [optimal, dite_eq_left h]
  exact h.exists_optimal.choose_spec

variable [IsProbabilityMeasure q] {l : Filter (ℕ × Ω)} {b : ℕ × Ω → ℝ}

namespace Tempering

/-- A finite difference with a fixed temperature multiplier. -/
theorem secant (h : B.Tempering Xs l b) {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => log (B.relative (b x * a) Xs x / B.relative (b x) Xs x) / (1 - a))
      l (𝓝 (B.lam * slope log 1 a)) := by
  have ht := ((h.ratio ha).log (rpow_pos_of_pos ha (-B.lam)).ne').div_const (1 - a)
  rw [log_rpow ha, ← neg_sub a 1, neg_mul, neg_div_neg_eq, mul_div_assoc] at ht
  rw [slope_def_field, log_one, sub_zero]
  simpa only [neg_sub] using ht

/-- A limiting derivative from secants. This holds at *any*
temperature satisfying `Tempering`, including adaptive choices. -/
theorem training_limit (h : B.Tempering Xs l b) :
    Tendsto (fun x => b x * B.training Xs x (b x)) l (𝓝 B.lam) := by
  have ht := ((Real.hasDerivAt_log one_ne_zero).tendsto_slope).const_mul B.lam
  rw [inv_one, mul_one] at ht
  refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
  · have he := (ht.mono_left (nhdsGT_le_nhdsNE 1)).eventually (lt_mem_nhds hc)
    obtain ⟨a, ha, ha'⟩ := (he.and self_mem_nhdsWithin).exists
    change 1 < a at ha'
    filter_upwards [h.valid, (h.secant (one_pos.trans ha')).eventually
      (lt_mem_nhds ha)] with x hv hx
    refine hx.trans_le ((div_le_iff_of_neg (sub_neg.mpr ha')).mpr ?_)
    convert hv.tangent (b x) (b x * a) using 1
    ring
  · have he := (ht.mono_left (nhdsLT_le_nhdsNE 1)).eventually (gt_mem_nhds hc)
    have hlo : ∀ᶠ a in 𝓝[<] (1:ℝ), 0 < a :=
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds one_pos)
    obtain ⟨a, ha, hp, ha'⟩ := (he.and (hlo.and self_mem_nhdsWithin)).exists
    change a < 1 at ha'
    filter_upwards [h.valid, (h.secant hp).eventually (gt_mem_nhds ha)] with x hv hx
    refine lt_of_le_of_lt ((le_div_iff₀ (sub_pos.mpr ha')).mpr ?_) hx
    convert hv.tangent (b x) (b x * a) using 1
    ring

/-- [Watanabe 2013, Theorem 4, leading order] for all schedules in
this window. The empirical reference loss can fluctuate on a larger
scale than log n. -/
theorem wbic_limit (h : B.Tempering Xs l b) {a : ℝ} (ha : 0 < a)
    (hb : Tendsto (fun x => b x * log x.1) l (𝓝 a)) :
    Tendsto (fun x => (B.wbic Xs x (b x) - x.1 * B.fit Xs x) / log x.1) l (𝓝 (B.lam/a)) := by
  refine (h.training_limit.div hb ha.ne').congr' ?_
  filter_upwards [h.pos] with x hp
  simp only [Pi.div_apply]
  rw [wbic, add_sub_cancel_left, mul_div_mul_left _ _ hp.ne']

/-- Consistency of the two-temperature learning coefficient estimator.
One schedule may be much smaller than the other. They only have to
be separated in relative terms. -/
theorem two_temperatures {c : ℕ × Ω → ℝ} (h : B.Tempering Xs l b) (k : B.Tempering Xs l c)
    {r : ℝ} (hr : r ≠ 1) (ht : Tendsto (fun x => b x / c x) l (𝓝 r)) :
    Tendsto (fun x => (B.wbic Xs x (b x) - B.wbic Xs x (c x)) /
      ((b x)⁻¹ - (c x)⁻¹)) l (𝓝 B.lam) := by
  have he := (h.training_limit.sub (ht.mul k.training_limit)).div
    (ht.const_sub 1) (sub_ne_zero.mpr (Ne.symm hr))
  rw [show B.lam - r * B.lam = B.lam * (1 - r) by ring,
    mul_div_cancel_right₀ _ (sub_ne_zero.mpr (Ne.symm hr))] at he
  refine he.congr' ?_
  filter_upwards [h.pos, k.pos] with x hp hq
  simp only [Pi.div_apply]
  rw [wbic, wbic, add_sub_add_left_eq_sub]
  rw [show 1 - b x / c x = b x * ((b x)⁻¹ - (c x)⁻¹) by
    rw [mul_sub, mul_inv_cancel₀ hp.ne', div_eq_mul_inv]]
  rw [show b x * B.training Xs x (b x) - b x / c x * (c x * B.training Xs x (c x)) =
    b x * (B.training Xs x (b x) - B.training Xs x (c x)) by field_simp]
  exact mul_div_mul_left _ _ hp.ne'

end Tempering

/-- Generalization version of the same extensive excess. -/
def generalization (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (β : ℝ) :=
  x.1 * gibbsGeneralizationError q B.p B.w₀ B.W B.φ β Xs x.1 x.2

theorem Valid.errors (h : B.Valid Xs x) {D ε : ℝ} (hd : B.Deviation Xs x D)
    (hp : 0 ≤ D) (hβ : 0 < β) (hε : 0 < ε) (hle : D * β ≤ ε ^ 2) :
    |β * B.training Xs x β - β * B.generalization Xs x β| ≤
      ε * (β * B.generalization Xs x β) + ε := by
  let μ := posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2
  let K := excessLoss q B.p B.w₀
  let Kn := empiricalExcessLoss B.p B.w₀ Xs x.1 x.2
  let s := x.1 * β
  let hp' : IsProbabilityMeasure μ := h.probability β
  obtain ⟨_, _, hu, hk⟩ := B.standing.analyticOnNhd_excessLoss
  have hi : Integrable K μ := h.posterior_integrable β (hk.mono hu).continuousOn
  have hi' : Integrable Kn μ := h.posterior_integrable β h.cont
  have he : ∀ᵐ w ∂μ, |s * (Kn w - K w)| ≤ ε * s * K w + ε := by
    unfold μ
    rw [B.tilt]
    refine ae_expMeasure_of_ae ((ae_withDensity_iff'
      B.prior_integrable.aemeasurable.ennreal_ofReal).mpr ?_)
    filter_upwards [hd.tempered B hp hβ hε hle] with w hw hφ
    exact hw (fun he => hφ (by simp [he]))
  have hu' := integral_mono_ae (((hi'.sub hi).const_mul s).abs)
    ((hi.const_mul (ε * s)).add (integrable_const ε)) he
  have hv := (abs_integral_le_integral_abs).trans hu'
  simp only [Pi.sub_apply, Pi.add_apply] at hv
  rw [integral_const_mul, integral_sub hi' hi,
    integral_add (hi.const_mul _) (integrable_const _), integral_const_mul, integral_const,
    probReal_univ, one_smul] at hv
  change |β * (x.1 * ∫ w, Kn w ∂μ) - β * (x.1 * ∫ w, K w ∂μ)| ≤
    ε * (β * (x.1 * ∫ w, K w ∂μ)) + ε
  unfold s at hv
  convert hv using 2 <;> ring

/-- At vanishing inverse temperature the generalization and training
errors have the same leading term. -/
theorem Tempering.generalization_limit (h : B.Tempering Xs l b) :
    Tendsto (fun x => b x * B.generalization Xs x (b x)) l (𝓝 B.lam) := by
  obtain ⟨ε, ht, he⟩ := h.slack
  have hl := (h.training_limit.sub ht).div (ht.const_add 1) (by simp)
  have hu := (h.training_limit.add ht).div (ht.const_sub 1) (by simp)
  simp only [sub_zero, add_zero, div_one] at hu hl
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hu
  all_goals
    filter_upwards [he, h.valid, h.pos, ht.eventually (gt_mem_nhds one_pos)] with x hx hv hb hh
    obtain ⟨hp, D, hd, ht', hle⟩ := hx
    have hu' := abs_le.mp (hv.errors ht' hd hb hp hle)
    change ε x < 1 at hh
    simp only [Pi.div_apply]
    first
    | rw [div_le_iff₀ (by positivity)]
    | rw [le_div_iff₀ (sub_pos.mpr hh)]
    linarith

section Schedules

variable (hn : Tendsto Prod.fst l atTop)
  (ht : ∀ a : ℝ, 0 < a → B.Tempering Xs l (invLog a))

omit [IsProbabilityMeasure q] in
theorem invLog_mul (a : ℝ) (hn : Tendsto Prod.fst l atTop) :
    Tendsto (fun x => invLog a x * log x.1) l (𝓝 a) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [(Profile.log_top.comp hn).eventually_gt_atTop 0] with x hx
  exact (div_mul_cancel₀ _ (ne_of_gt hx)).symm

include hn ht

/-- Inverse temperature calibration. Achieving a specified positive
limiting excess per log n forces the inverse logarithmic scale.
No regularity or positivity assumption on the estimator b is needed. -/
theorem wbic_iff {a : ℝ} (ha : 0 < a) :
    Tendsto (fun x => (B.wbic Xs x (b x) - x.1 * B.fit Xs x) / log x.1) l (𝓝 (B.lam / a)) ↔
    Tendsto (fun x => b x * log x.1) l (𝓝 a) := by
  have hp := B.positive_type.1
  have hn' : ∀ᶠ x in l, 0 < log x.1 := (Profile.log_top.comp hn).eventually_gt_atTop 0
  have hw (c : ℝ) (hc : 0 < c) := (ht c hc).wbic_limit hc (invLog_mul c hn)
  simp only [wbic, add_sub_cancel_left] at hw ⊢
  have he (c : ℝ) (hc : 0 < c) (d : ℝ) (_hd : 0 < d) (hcd : c < d) :
      B.lam / d < B.lam / c := div_lt_div_of_pos_left hp hc hcd
  constructor
  · intro h
    refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
    · obtain ⟨d, hd, hd'⟩ := exists_between (max_lt ha hc)
      obtain ⟨hd₀, hcd⟩ := max_lt_iff.mp hd
      filter_upwards [hn', (ht d hd₀).valid,
        h.eventually_lt (hw d hd₀) (he d hd₀ a ha hd')] with x hx hv hx'
      have hh := (div_lt_div_iff_of_pos_right hx).mp hx'
      exact hcd.trans ((div_lt_iff₀ hx).mp (lt_of_not_ge fun hle =>
        hh.not_ge (hv.antitone hle)))
    · have hc' := ha.trans hc
      filter_upwards [hn', (ht c hc').valid,
        (hw c hc').eventually_lt h (he a ha c hc' hc)] with x hx hv hx'
      have hh := (div_lt_div_iff_of_pos_right hx).mp hx'
      exact (lt_div_iff₀ hx).mp (lt_of_not_ge fun hle => hh.not_ge (hv.antitone hle))
  · intro h
    refine tendsto_order.mpr ⟨fun c hc => ?_, fun c hc => ?_⟩
    · have hv : Tendsto (fun d : ℝ => B.lam / d) (𝓝[>] a) (𝓝 (B.lam / a)) :=
        tendsto_const_nhds.div (tendsto_id.mono_left nhdsWithin_le_nhds) ha.ne'
      have hi : ∀ᶠ d in 𝓝[>] a, a < d := self_mem_nhdsWithin
      obtain ⟨d, hd, hd'⟩ := (hi.and (hv.eventually (lt_mem_nhds hc))).exists
      have hd₀ := ha.trans hd
      filter_upwards [hn', (ht d hd₀).valid, h.eventually (gt_mem_nhds hd),
        (hw d hd₀).eventually (lt_mem_nhds hd')] with x hx hv hx' h'
      exact h'.trans_le (div_le_div_of_nonneg_right (hv.antitone
        ((lt_div_iff₀ hx).mpr hx').le) hx.le)
    · have hc' : 0 < c := (div_pos hp ha).trans hc
      obtain ⟨d, hd, hd'⟩ := exists_between ((div_lt_comm₀ ha hc').mp hc)
      have hd₀ := (div_pos hp hc').trans hd
      filter_upwards [hn', (ht d hd₀).valid, h.eventually (lt_mem_nhds hd'),
        (hw d hd₀).eventually (gt_mem_nhds ((div_lt_comm₀ hc' hd₀).mp hd))] with x hx hv hx' h'
      exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hv.antitone
        ((div_lt_iff₀ hx).mpr hx').le) hx.le) h'

/-- Even when some samples have constant loss, with high probability
(or eventually along a good path) the optimal temperature is unique. -/
theorem eventually_unique :
    ∀ᶠ x in l, ∃! a, B.Optimal Xs x a := by
  have he := (ht 1 one_pos).wbic_limit one_pos (invLog_mul 1 hn)
  have hf := (ht 2 zero_lt_two).wbic_limit zero_lt_two (invLog_mul 2 hn)
  have hlt : B.lam / 2 < B.lam / 1 := by rw [div_one]; exact half_lt_self B.positive_type.1
  filter_upwards [(ht 1 one_pos).valid, hf.eventually_lt he hlt] with x hx hh
  rw [hx.unique_iff]
  by_contra hv
  rw [wbic, wbic, hx.constant hv (invLog 2 x) (invLog 1 x)] at hh
  exact lt_irrefl _ hh

/-- [Watanabe 2013, Corollary 2, leading order]. This also applies to
any approximate root with error smaller than log n. -/
theorem optimal_scale
    (hr : Tendsto (fun x => B.residual 1 Xs x / log x.1) l (𝓝 0)) :
    Tendsto (fun x => (B.wbic Xs x (b x) - (B.energy 1 Xs x + log B.mass)) / log x.1)
      l (𝓝 0) ↔ Tendsto (fun x => b x * log x.1) l (𝓝 1) := by
  have hh := wbic_iff (b := b) hn ht one_pos
  rw [div_one] at hh
  rw [← hh]
  have hn' : Tendsto (fun x => log x.1) l atTop := Profile.log_top.comp hn
  have hp := (tendsto_const_nhds (x := B.lam)).sub
    ((Profile.logLog_div_log.comp hn).const_mul ((B.m : ℝ) - 1))
  have hv := (hp.add hr).add (tendsto_const_nhds (x := log B.mass) |>.div_atTop hn')
  rw [mul_zero, sub_zero, add_zero, add_zero] at hv
  constructor
  · intro h
    have hi := h.add hv
    rw [zero_add] at hi
    refine hi.congr' ?_
    filter_upwards [hn'.eventually_gt_atTop 0] with x hx
    simp only [Function.comp_def, B.energy_eq, one_mul, penalty]
    field_simp
    ring
  · intro h
    have hi := h.sub hv
    rw [sub_self] at hi
    refine hi.congr' ?_
    filter_upwards [hn'.eventually_gt_atTop 0] with x hx
    simp only [Function.comp_def, B.energy_eq, one_mul, penalty]
    field_simp
    ring

theorem optimal_limit (hr : Tendsto (fun x => B.residual 1 Xs x / log x.1) l (𝓝 0)) :
    Tendsto (fun x => B.optimal Xs x * log x.1) l (𝓝 1) := by
  refine (optimal_scale hn ht hr).mp (tendsto_const_nhds.congr' ?_)
  filter_upwards [(ht 1 one_pos).valid] with x hx
  rw [hx.optimal_spec.2, sub_self, zero_div]

/-- [Watanabe 2013, Corollary 3, equation (22)]. Neither reference
loss nor prior normalizing constant is required. -/
theorem invLog_estimator {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hne : a ≠ c) :
    Tendsto (fun x => (B.wbic Xs x (invLog a x) - B.wbic Xs x (invLog c x)) /
      ((invLog a x)⁻¹ - (invLog c x)⁻¹)) l (𝓝 B.lam) := by
  refine (ht a ha).two_temperatures (ht c hc)
    (show a/c ≠ 1 by rwa [Ne, div_eq_one_iff_eq hc.ne']) (tendsto_const_nhds.congr' ?_)
  filter_upwards [(Profile.log_top.comp hn).eventually_gt_atTop 0] with x hx
  exact (div_div_div_cancel_right₀ (ne_of_gt hx) a c).symm

end Schedules

/-! ## Joint recovery from three free energies

For effective sample sizes t, t², t³, eliminate the unknown empirical
reference between successive energies. The resulting quantities G₁, G₂
satisfy Gⱼ = jλ log t − (m−1) log(j log t) − log A + o(1).
The contrast G₂ − 2G₁ now isolates m. Rounding the integer before
estimating λ removes its bias on the scale of the constant term.
-/

section Recovery

variable {t : ℕ × Ω → ℝ}

/-- The value t can be chosen from the data. -/
def powerSchedule (t : ℕ × Ω → ℝ) (j : ℕ) (x : ℕ × Ω) := t x ^ j / x.1

def detrend (B : Basin q) (Xs : ℕ → Ω → X) (t : ℕ × Ω → ℝ) (j : ℕ) (x : ℕ × Ω) :=
  B.energy (powerSchedule t j x) Xs x - B.energy (powerSchedule t (j + 1) x) Xs x / t x

def estimateM (B : Basin q) (Xs : ℕ → Ω → X) (t : ℕ × Ω → ℝ) (x : ℕ × Ω) : ℤ :=
  round (1 + (B.detrend Xs t 2 x - 2 * B.detrend Xs t 1 x) / log (log (t x)))

def estimateLam (B : Basin q) (Xs : ℕ → Ω → X) (t : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  (B.detrend Xs t 2 x - B.detrend Xs t 1 x + (B.estimateM Xs t x - 1 : ℝ) * log 2) / log (t x)

def estimateAmplitude (B : Basin q) (Xs : ℕ → Ω → X) (t : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  exp (B.detrend Xs t 2 x - 2 * B.detrend Xs t 1 x -
    (B.estimateM Xs t x - 1 : ℝ) * (log (log (t x)) - log 2))

/-- Exact multiplicity recovery, coefficient error small enough to
predict relative weights at scale t, and consistent amplitude. -/
structure Recovery (B : Basin q) (Xs : ℕ → Ω → X) (l : Filter (ℕ × Ω)) (t : ℕ × Ω → ℝ) : Prop where
  multiplicity : ∀ᶠ x in l, B.estimateM Xs t x = ↑B.m
  coefficient : Tendsto (fun x => B.estimateLam Xs t x) l (𝓝 B.lam)
  precision : Tendsto (fun x => (B.estimateLam Xs t x - B.lam) * log (t x)) l (𝓝 0)
  amplitude : Tendsto (fun x => B.estimateAmplitude Xs t x) l (𝓝 B.amplitude)

variable (hn : Tendsto Prod.fst l atTop) (hs : Tendsto t l atTop)

include hn hs

theorem power_limit {j : ℕ} (hj : 0 < j) (h : B.Tempering Xs l (powerSchedule t j)) :
    Tendsto (fun x => B.energy (powerSchedule t j x) Xs x - t x ^ j * B.fit Xs x -
      (B.lam * j * log (t x) - (B.m - 1 : ℝ) * log (log (t x)))) l
      (𝓝 (-log B.amplitude - (B.m - 1 : ℝ) * log j)) := by
  refine (h.energy_limit.sub_const ((B.m - 1 : ℝ) * log j)).congr' ?_
  filter_upwards [h.scale.eventually_gt_atTop 1, hn.eventually (eventually_gt_atTop 0),
    hs.eventually_gt_atTop 1] with x hu hn' hs'
  have hp : 0 < (x.1 : ℝ) := by positivity
  have he : x.1 * powerSchedule t j x = t x ^ j := mul_div_cancel₀ _ hp.ne'
  rw [he] at hu
  rw [approximation, ← mul_assoc, mul_comm (powerSchedule t j x), he, laplaceScale,
    log_mul (rpow_pos_of_pos (one_pos.trans hu) _).ne' (rpow_pos_of_pos (log_pos hu) _).ne',
    log_rpow (one_pos.trans hu), log_rpow (log_pos hu), log_pow,
    log_mul (by positivity : (j:ℝ) ≠ 0) (log_pos hs').ne']
  ring

theorem detrend_limit {j : ℕ} (hj : 0 < j) (h : B.Tempering Xs l (powerSchedule t j))
    (h' : B.Tempering Xs l (powerSchedule t (j + 1))) :
    Tendsto (fun x => B.detrend Xs t j x -
      (B.lam * j * log (t x) - (B.m - 1 : ℝ) * log (log (t x)))) l
      (𝓝 (-log B.amplitude - (B.m - 1 : ℝ) * log j)) := by
  have he := (power_limit hn hs (Nat.succ_pos j) h').div_atTop hs
  have hl := Profile.log_div.comp hs
  have hh := (Profile.log_div.comp (tendsto_log_atTop.comp hs)).mul hl
  have ht := (power_limit hn hs hj h).sub (he.add
    ((hl.const_mul (B.lam * (↑(j + 1 : ℕ) : ℝ))).sub (hh.const_mul (B.m - 1 : ℝ))))
  simp only [mul_zero, zero_add, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [hs.eventually_gt_atTop 1] with x hx
  have hp := one_pos.trans hx
  have hlog := log_pos hx
  simp only [Function.comp_def, detrend, pow_succ]
  field_simp
  ring

/-- Three temperatures suffice. Only differences of *empirical* free
energies enter the formulas. The fit, the true data law and the
Watanabe exponents are absent from the estimators. -/
theorem recover (h₁ : B.Tempering Xs l (powerSchedule t 1))
    (h₂ : B.Tempering Xs l (powerSchedule t 2)) (h₃ : B.Tempering Xs l (powerSchedule t 3)) :
    B.Recovery Xs l t := by
  have hu := detrend_limit hn hs (j := 1) one_pos h₁ h₂
  have hv := detrend_limit hn hs (j := 2) zero_lt_two h₂ h₃
  simp only [Nat.cast_one, Nat.cast_ofNat, log_one, mul_zero, sub_zero, mul_one] at hu hv
  have hc : Tendsto (fun x => B.detrend Xs t 2 x - 2 * B.detrend Xs t 1 x -
      (B.m - 1 : ℝ) * (log (log (t x)) - log 2)) l (𝓝 (log B.amplitude)) := by
    have hw := (hv.sub (hu.const_mul 2)).add_const ((B.m - 1 : ℝ) * log 2)
    convert hw using 2
    · ring
    · ring
  have hl := tendsto_log_atTop.comp hs
  have hh := tendsto_log_atTop.comp hl
  have ht : Tendsto (fun x => 1 + (B.detrend Xs t 2 x - 2 * B.detrend Xs t 1 x) /
      log (log (t x))) l (𝓝 (B.m : ℝ)) := by
    have hw := ((hc.sub_const ((B.m - 1 : ℝ) * log 2)).div_atTop hh).const_add (B.m : ℝ)
    rw [add_zero] at hw
    refine hw.congr' ?_
    filter_upwards [hh.eventually_gt_atTop 0] with x hx
    change 0 < log (log (t x)) at hx
    simp only [Function.comp_def]
    field_simp
    ring
  have hm : ∀ᶠ x in l, B.estimateM Xs t x = ↑B.m := by
    filter_upwards [ht.eventually (Ioo_mem_nhds
      (sub_lt_self _ (by norm_num : (0:ℝ) < 1/2))
      (lt_add_of_pos_right _ (by norm_num : (0:ℝ) < 1/2)))] with x hx
    rw [estimateM, round_eq_iff, Int.cast_natCast]
    exact ⟨hx.1.le, hx.2⟩
  have hp : Tendsto (fun x => (B.estimateLam Xs t x - B.lam) * log (t x)) l (𝓝 0) := by
    have hw := (hv.sub hu).add_const ((B.m - 1 : ℝ) * log 2)
    rw [show -log B.amplitude - (B.m - 1 : ℝ) * log 2 - -log B.amplitude +
      (B.m - 1 : ℝ) * log 2 = 0 by ring] at hw
    refine hw.congr' ?_
    filter_upwards [hm, hs.eventually_gt_atTop 1] with x hx hx'
    rw [estimateLam, hx, Int.cast_natCast, sub_mul _ B.lam, div_mul_cancel₀ _ (log_pos hx').ne']
    ring
  refine ⟨hm, ?_, hp, ?_⟩
  · have hw := (hp.div_atTop hl).add_const B.lam
    rw [zero_add] at hw
    refine hw.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 1] with x hx
    simp only [Function.comp_def, mul_div_cancel_right₀ _ (log_pos hx).ne', sub_add_cancel]
  · have hw := hc.rexp
    rw [exp_log B.amplitude_pos] at hw
    refine hw.congr' ?_
    filter_upwards [hm] with x hx
    rw [estimateAmplitude, hx, Int.cast_natCast]

end Recovery

def effective (α : ℝ) (x : ℕ × Ω) := (x.1 : ℝ) ^ α

theorem power_window {α : ℝ} (ha : 0 < α) (ha' : α * 3 < 1)
    (hn : Tendsto Prod.fst l atTop) {j : ℕ} (hj : 0 < j) (hj' : j ≤ 3) :
    Tendsto (fun x => x.1 * powerSchedule (effective α) j x) l atTop ∧
    Tendsto (powerSchedule (effective α) j) l (𝓝 0) ∧
    Tendsto (fun x => powerSchedule (effective α) j x * log x.1) l (𝓝 0) := by
  have htop : Tendsto (fun x => (x.1 : ℝ)) l atTop := tendsto_natCast_atTop_atTop.comp hn
  have hp : 0 < 1 - α * j := sub_pos.mpr ((mul_le_mul_of_nonneg_left
    (by exact_mod_cast hj' : (j:ℝ) ≤ 3) ha.le).trans_lt ha')
  have he : ∀ᶠ x in l, powerSchedule (effective α) j x = (x.1 : ℝ) ^ (-(1 - α * j)) := by
    filter_upwards [htop.eventually_gt_atTop 0] with x hx
    rw [powerSchedule, effective, neg_sub, rpow_sub hx, rpow_one, rpow_mul_natCast hx.le]
  refine ⟨?_, ((tendsto_rpow_neg_atTop hp).comp htop).congr' (he.mono fun _ h => h.symm), ?_⟩
  · refine ((tendsto_rpow_atTop (show 0 < α * j by positivity)).comp htop).congr' ?_
    filter_upwards [htop.eventually_gt_atTop 0] with x hx
    simp only [Function.comp_def, powerSchedule, effective, rpow_mul_natCast hx.le,
      mul_div_cancel₀ _ hx.ne']
  · refine ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp htop).congr' ?_
    filter_upwards [he] with x hx
    simp only [Function.comp_def, hx, rpow_neg (Nat.cast_nonneg _), div_eq_mul_inv,
      mul_comm (log _)]

/-! ## Predicting competing posterior weights from the same three energies -/

section Prediction

variable {t c : ℕ × Ω → ℝ}

omit [IsProbabilityMeasure q] in
/-- A smaller inverse temperature inherits the error estimate as
long as its own effective sample size still diverges. -/
theorem Tempering.of_le (h : B.Tempering Xs l c) (hs : Tendsto (fun x => x.1 * b x) l atTop)
    (hb : ∀ᶠ x in l, b x ≤ c x) : B.Tempering Xs l b := by
  obtain ⟨D, hd, ht⟩ := h.small
  refine ⟨h.valid, hs, D, hd, squeeze_zero' ?_ ?_ ht⟩
  · filter_upwards [hd, hs.eventually_gt_atTop 0] with x hx hp
    exact mul_nonneg hx.1 (pos_of_mul_pos_right hp (Nat.cast_nonneg _)).le
  · filter_upwards [hd, hb] with x hx hu using mul_le_mul_of_nonneg_left hu hx.1

def estimatedPenalty (B : Basin q) (Xs : ℕ → Ω → X) (t : ℕ × Ω → ℝ) (x : ℕ × Ω) (u : ℝ) :=
  B.estimateLam Xs t x * log u - (B.estimateM Xs t x - 1 : ℝ) * log (log u) -
    log (B.estimateAmplitude Xs t x)

/-- Anchor the empirical reference estimate at the largest scale
after subtracting its estimated penalty, including the constant. -/
def predict (B : Basin q) (Xs : ℕ → Ω → X) (t : ℕ × Ω → ℝ) (x : ℕ × Ω) (β : ℝ) :=
  let c := powerSchedule t 3 x
  β / c * (B.energy c Xs x - B.estimatedPenalty Xs t x (x.1 * c)) +
    B.estimatedPenalty Xs t x (x.1 * β)

theorem Recovery.corrected (h : B.Recovery Xs l t) (ht : Tendsto t l atTop)
    (hc : B.Tempering Xs l b) (hu : ∀ᶠ x in l, b x ≤ powerSchedule t 3 x) :
    Tendsto (fun x => B.energy (b x) Xs x - B.estimatedPenalty Xs t x (x.1 * b x) -
      b x * (x.1 * B.fit Xs x)) l (𝓝 0) := by
  have hsmall : Tendsto (fun x => (B.estimateLam Xs t x - B.lam) * log (x.1 * b x))
      l (𝓝 0) := by
    have hp := h.precision.abs.mul_const 3
    rw [abs_zero, zero_mul] at hp
    refine squeeze_zero_norm' ?_ hp
    filter_upwards [hu, hc.scale.eventually_gt_atTop 1,
      ht.eventually_gt_atTop 1] with x hx hs hs'
    have hn : (x.1:ℝ) ≠ 0 := left_ne_zero_of_mul (one_pos.trans hs).ne'
    have he := mul_le_mul_of_nonneg_left hx (Nat.cast_nonneg x.1 (α := ℝ))
    rw [powerSchedule, mul_div_cancel₀ _ hn] at he
    have hl := log_le_log (one_pos.trans hs) he
    rw [log_pow, Nat.cast_ofNat, mul_comm 3] at hl
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (log_pos hs), abs_of_pos (log_pos hs'),
      mul_assoc]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  have he := (hc.energy_limit.sub hsmall).add (h.amplitude.log B.amplitude_pos.ne')
  rw [sub_zero, neg_add_cancel] at he
  refine he.congr' ?_
  filter_upwards [h.multiplicity, hc.scale.eventually_gt_atTop 1] with x hx hs
  have hp := one_pos.trans hs
  rw [estimatedPenalty, hx, Int.cast_natCast, approximation, laplaceScale,
    log_mul (rpow_pos_of_pos hp _).ne' (rpow_pos_of_pos (log_pos hs) _).ne',
    log_rpow hp, log_rpow (log_pos hs)]
  ring

/-- Prediction at *any* other inverse temperature up to the third,
even if chosen adaptively. Accuracy is additive o(1) in free energy. -/
theorem Recovery.predict_limit (h : B.Recovery Xs l t) (ht : Tendsto t l atTop)
    (hc : B.Tempering Xs l (powerSchedule t 3))
    (hs : Tendsto (fun x => x.1 * b x) l atTop)
    (hu : ∀ᶠ x in l, b x ≤ powerSchedule t 3 x) :
    Tendsto (fun x => B.energy (b x) Xs x - B.predict Xs t x (b x)) l (𝓝 0) := by
  have he := h.corrected ht hc (Eventually.of_forall fun _ => le_rfl)
  have hf := h.corrected ht (hc.of_le hs hu) hu
  have hh := hf.abs.add he.abs
  rw [abs_zero, add_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [hu, hc.pos, (hc.of_le hs hu).pos] with x hx hp hp'
  let c := powerSchedule t 3 x
  have hle : |b x / c| ≤ 1 := by
    rw [abs_of_pos (div_pos hp' hp), div_le_one hp]
    exact hx
  let err (a : ℝ) := B.energy a Xs x - B.estimatedPenalty Xs t x (x.1 * a) -
    a * (x.1 * B.fit Xs x)
  have heq : B.energy (b x) Xs x - B.predict Xs t x (b x) =
      err (b x) - b x / c * err c := by
    simp only [err, predict, c]
    field_simp
    ring
  rw [Real.norm_eq_abs, heq]
  refine (abs_sub _ _).trans (add_le_add le_rfl ?_)
  rw [abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hle

/-- The estimated competition is accurate for all nonnegative posterior
observables and arbitrary shifts, including shifts chosen from the data. -/
theorem predict_posterior {I : Type*} [Fintype I] [Nonempty I] (D : I → Basin q)
    (hn : Tendsto Prod.fst l atTop) (ht : Tendsto t l atTop)
    (h₁ : ∀ i, (D i).Tempering Xs l (powerSchedule t 1))
    (h₂ : ∀ i, (D i).Tempering Xs l (powerSchedule t 2))
    (h₃ : ∀ i, (D i).Tempering Xs l (powerSchedule t 3))
    (hs : Tendsto (fun x => x.1 * b x) l atTop)
    (hu : ∀ᶠ x in l, b x ≤ powerSchedule t 3 x) {ε : ℝ} (hp : 0 < ε) :
    ∀ᶠ x in l, PosteriorBounds (exp ε) (energies D (b x) Xs x)
      (fun i => (D i).predict Xs t x (b x)) := by
  have he (i) := (recover hn ht (h₁ i) (h₂ i) (h₃ i)).predict_limit ht (h₃ i) hs hu
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (((he i).sub (he j)).abs).eventually
      (gt_mem_nhds (show |(0:ℝ) - 0| < ε by simpa))] with x hx
  refine posterior_bounds fun i j => ?_
  rw [sub_sub_sub_comm]
  exact (hx i j).le

end Prediction

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (B)

/-- Leading-order WBIC at Watanabe's schedule in probability,
on arbitrary observation spaces. -/
theorem wbic_consistent (hiid : IsIIDSample q Xs P) :
    TendstoInMeasure P (fun n ω => (B.wbic Xs (n, ω) (1 / log n) -
      n * B.fit Xs (n, ω)) / log n) atTop (fun _ => B.lam) := by
  have hh := (B.tempering_invLog hiid one_pos).wbic_limit one_pos (invLog_mul 1 horizon)
  rw [div_one] at hh
  exact tendsto_inProbability_iff.mp hh

theorem optimal_consistent (hiid : IsIIDSample q Xs P) :
    (∀ᶠ x in inProbability P, ∃! a, B.Optimal Xs x a) ∧
    TendstoInMeasure P (fun n ω => B.optimal Xs (n, ω) * log n) atTop (fun _ => 1) := by
  have ht (a : ℝ) (ha : 0 < a) := B.tempering_invLog hiid ha
  have hr := (B.residual_tight one_pos hiid).div_tendsto_zero Profile.log_top
  have hh := optimal_limit horizon ht hr
  exact ⟨eventually_unique horizon ht, tendsto_inProbability_iff.mp hh⟩

theorem estimator_consistent (hiid : IsIIDSample q Xs P)
    {a c : ℝ} (ha : 0 < a) (hc : 0 < c) (hne : a ≠ c) :
    TendstoInMeasure P (fun n ω => (B.wbic Xs (n, ω) (a / log n) -
      B.wbic Xs (n, ω) (c / log n)) / ((a / log n)⁻¹ - (c / log n)⁻¹))
      atTop (fun _ => B.lam) := by
  have ht (t : ℝ) (hp : 0 < t) := B.tempering_invLog hiid hp
  have hh := invLog_estimator horizon ht ha hc hne
  exact tendsto_inProbability_iff.mp hh

/-- On finite observation spaces these conclusions hold almost surely
on the same stream, simultaneously over all pairs of positive scales. -/
theorem wbic_strong [Finite X] [Nonempty X] [MeasurableSingletonClass X]
    (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, (∀ᶠ n in atTop, ∃! a, B.Optimal Xs (n, ω) a) ∧
      Tendsto (fun n => B.optimal Xs (n, ω) * log n) atTop (𝓝 1) ∧
      (∀ a : ℝ, 0 < a → Tendsto (fun n => (B.wbic Xs (n, ω) (a / log n) -
        n * B.fit Xs (n, ω)) / log n) atTop (𝓝 (B.lam / a))) ∧
      ∀ a c : ℝ, 0 < a → 0 < c → a ≠ c →
        Tendsto (fun n => (B.wbic Xs (n, ω) (a / log n) - B.wbic Xs (n, ω) (c / log n)) /
          ((a / log n)⁻¹ - (c / log n)⁻¹)) atTop (𝓝 B.lam) := by
  filter_upwards [B.ae_tempering_invLog hiid, B.residual_log hiid one_pos] with ω ht hr
  have hn : Tendsto Prod.fst (Filter.map (fun n : ℕ => (n, ω)) atTop) atTop :=
    tendsto_map' tendsto_id
  exact ⟨eventually_map.mp (eventually_unique hn ht),
    tendsto_map'_iff.mp (optimal_limit hn ht (tendsto_map' hr)),
    fun a ha => tendsto_map'_iff.mp ((ht a ha).wbic_limit ha (invLog_mul a hn)),
    fun _ _ ha hc he => tendsto_map'_iff.mp (invLog_estimator hn ht ha hc he)⟩

/-- For any 0 < α < 1/3, take effective sample sizes n^α, n^(2α),
n^(3α). This works for misspecified basins and unnormalized priors. -/
theorem recovery_consistent (hiid : IsIIDSample q Xs P) {α : ℝ} (ha : 0 < α) (ha' : α * 3 < 1) :
    B.Recovery Xs (inProbability P) (effective α) := by
  have hs : Tendsto (effective α) (inProbability P) atTop :=
    (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp horizon)
  have ht (j : ℕ) (hj : 0 < j) (hj' : j ≤ 3) :
      B.Tempering Xs (inProbability P) (powerSchedule (effective α) j) := by
    obtain ⟨hu, hv, _⟩ := power_window ha ha' (horizon (P := P)) hj hj'
    exact B.tempering hiid hv hu
  exact recover horizon hs (ht 1 one_pos (by decide)) (ht 2 (by decide) (by decide))
    (ht 3 (by decide) le_rfl)

/-- Almost-sure recovery on a finite alphabet, simultaneously over
all admissible powers. -/
theorem recovery_strong [Finite X] [Nonempty X] [MeasurableSingletonClass X]
    (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ α : ℝ, 0 < α → α * 3 < 1 →
      B.Recovery Xs (Filter.map (fun n => (n, ω)) atTop) (effective α) := by
  filter_upwards [B.ae_tempering hiid] with ω hw α ha ha'
  let l := Filter.map (fun n : ℕ => (n, ω)) atTop
  have hn : Tendsto Prod.fst l atTop := tendsto_map' tendsto_id
  have hs : Tendsto (effective α) l atTop :=
    (tendsto_rpow_atTop ha).comp (tendsto_natCast_atTop_atTop.comp hn)
  have ht (j : ℕ) (hj : 0 < j) (hj' : j ≤ 3) :
      B.Tempering Xs l (powerSchedule (effective α) j) := by
    obtain ⟨hu, _, hv⟩ := power_window ha ha' hn hj hj'
    exact hw _ 0 (tendsto_map'_iff.mp hv) (tendsto_map'_iff.mp hu)
  exact recover hn hs (ht 1 one_pos (by decide)) (ht 2 (by decide) (by decide))
    (ht 3 (by decide) le_rfl)

end Rati.SLT.Phase.Basin
