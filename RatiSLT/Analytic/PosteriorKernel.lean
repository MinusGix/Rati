/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Thermodynamics
import RatiSLT.Analytic.LocalPosterior

/-!
# The posterior kernel on parameter space

Keeping the location mark in the radial integral and pushing through
the resolution gives a random probability measure on the original
parameters. The field argument already includes the factor √β, so
the same continuous map works down to zero. Every tilt has the same
null sets, even if different charts cover the same parameter.

We compare all bounded Lipschitz tests at once. This distinction
matters because taking a moving test after observing the data need
not preserve a pointwise asymptotic formula.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin.Atlas

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Radial
open scoped NNReal ENNReal
attribute [local instance] ResolutionAtlas.faceMetric

variable {X : Type*} [MeasurableSpace X] {q : Measure X} {B : Basin q} (A : B.Atlas)

/-- Actual parameter represented by a chart point. -/
def project : C(A.R.FaceDomain, Fin B.d → ℝ) :=
  ⟨fun u => A.R.g u.1 u.2, continuous_sigma fun α =>
    (A.R.g_analytic α).continuousOn.comp_continuous continuous_subtype_val fun u => u.2⟩

theorem project_mem (u : A.R.FaceDomain) : A.project u ∈ B.W :=
  A.R.g_mapsTo u.1 u.2.2

/-- Radial integral normalized by the partition function. -/
def tiltDensity (z : A.R.ChartFunctions) (u : A.R.FaceDomain) : ℝ :=
  frozenInner A.R.rlct 1 (A.R.chartFieldCM z u) / A.R.limitFunctional 1 z

theorem tilt_pos (z : A.R.ChartFunctions) (u : A.R.FaceDomain) :
    0 < A.tiltDensity z u :=
  div_pos (frozenInner_pos A.R.rlct_pos one_pos _) (A.R.limitFunctional_pos one_pos z)

theorem tilt_continuous :
    Continuous (uncurry A.tiltDensity) := by
  have h := A.R.toResolutionAtlas.continuous_chartFieldCM
  exact ((continuous_frozenInner A.R.rlct_pos one_pos).comp
    ((h.comp continuous_fst).eval continuous_snd)).div
      ((A.R.toResolutionAtlas.continuous_limitFunctional one_pos).comp continuous_fst)
      fun x => (A.R.limitFunctional_pos one_pos x.1).ne'

theorem tilt_cont (z : A.R.ChartFunctions) : Continuous (A.tiltDensity z) :=
  ((continuous_frozenInner A.R.rlct_pos one_pos).comp (A.R.chartFieldCM z).continuous).div_const _

theorem integral_tilt (z : A.R.ChartFunctions) :
    ∫ u, A.tiltDensity z u ∂A.R.essentialFaceMeasure = 1 := by
  unfold tiltDensity
  rw [integral_div]
  change GaussianPosterior.compactD 1 _ _ (A.R.chartFieldCM z) / _ = _
  rw [A.R.toResolutionAtlas.compactD_essentialFaceMeasure one_pos,
    A.R.toResolutionAtlas.toChartFunctions_chartFieldCM,
    div_self (A.R.limitFunctional_pos one_pos z).ne']

/-- Probability law on parameter locations obtained by projecting the
tilted essential face. -/
def kernel (z : A.R.ChartFunctions) : ProbabilityMeasure (Fin B.d → ℝ) :=
  ⟨(A.R.essentialFaceMeasure.withDensity (fun u => ENNReal.ofReal (A.tiltDensity z u))).map
    A.project, by
      constructor
      rw [Measure.map_apply A.project.continuous.measurable MeasurableSet.univ,
        preimage_univ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
        ← ofReal_integral_eq_lintegral_ofReal
          (Continuous.integrable_of_compactSpace _ (A.tilt_cont z))
          (.of_forall fun u => (A.tilt_pos z u).le),
        A.integral_tilt, ENNReal.ofReal_one]⟩

theorem kernel_ac (z y : A.R.ChartFunctions) :
    (A.kernel z : Measure (Fin B.d → ℝ)) ≪ (A.kernel y : Measure (Fin B.d → ℝ)) :=
  (withDensity_absolutelyContinuous _ _ |>.trans
    (withDensity_absolutelyContinuous' (A.tilt_cont y).measurable.ennreal_ofReal.aemeasurable
      (.of_forall fun u => (ENNReal.ofReal_pos.mpr (A.tilt_pos y u)).ne'))).map
    A.project.continuous.measurable

theorem kernel_ae (z : A.R.ChartFunctions) :
    ∀ᵐ w ∂(A.kernel z : Measure (Fin B.d → ℝ)), w ∈ B.W :=
  ae_map_iff A.project.continuous.measurable.aemeasurable B.standing.compact.measurableSet
    |>.mpr (.of_forall A.project_mem)

theorem kernel_integral (z : A.R.ChartFunctions) (g : C((Fin B.d → ℝ), ℝ)) :
    ∫ w, g w ∂(A.kernel z : Measure (Fin B.d → ℝ)) =
      ∫ u, g (A.project u) * A.tiltDensity z u ∂A.R.essentialFaceMeasure := by
  unfold kernel
  rw [ProbabilityMeasure.coe_mk, integral_map A.project.continuous.measurable.aemeasurable
    g.continuous.aestronglyMeasurable, integral_withDensity_eq_integral_toReal_smul
    (A.tilt_cont z).measurable.ennreal_ofReal (.of_forall fun u => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards with u
  rw [ENNReal.toReal_ofReal (A.tilt_pos z u).le, smul_eq_mul, mul_comm]

/-- Signed test amplitude in chart coordinates. -/
def lifted (g : C((Fin B.d → ℝ), ℝ)) : A.R.ChartFunctions :=
  A.R.toChartFunctions (g.comp A.project)

theorem kernel_limit (z : A.R.ChartFunctions) (g : C((Fin B.d → ℝ), ℝ)) :
    limit A.R.toResolutionAtlas 1 0 z (A.R.chartWeightCM * A.lifted g) =
      (∫ w, g w ∂(A.kernel z : Measure (Fin B.d → ℝ))) * A.R.limitFunctional 1 z := by
  rw [A.kernel_integral]
  simp only [tiltDensity, ← mul_div_assoc, integral_div,
    div_mul_cancel₀ _ (A.R.limitFunctional_pos one_pos z).ne']
  have h := A.R.toResolutionAtlas.integral_radial_essentialFaceMeasure
    (p := 0) one_pos (by simpa using A.R.rlct_pos)
    (A.R.chartFieldCM z) (g.comp A.project)
  rw [add_zero, A.R.toResolutionAtlas.toChartFunctions_chartFieldCM] at h
  exact h.symm

private theorem integral_family {Y Z : Type*} [TopologicalSpace Y] [TopologicalSpace Z]
    [CompactSpace Y] [MeasurableSpace Y] [OpensMeasurableSpace Y]
    (μ : Measure Y) [IsFiniteMeasure μ] (f : Z → Y → ℝ)
    (hf : Continuous (uncurry f)) :
    Continuous fun z => ∫ y, f z y ∂μ := by
  have hi : LipschitzWith (μ univ).toNNReal (fun g : C(Y, ℝ) => ∫ y, g y ∂μ) := by
    refine lipschitzWith_iff_dist_le_mul.mpr fun g h => ?_
    rw [dist_eq_norm, dist_eq_norm, ← integral_sub
      (Continuous.integrable_of_compactSpace _ g.continuous)
      (Continuous.integrable_of_compactSpace _ h.continuous), mul_comm]
    exact norm_integral_le_of_norm_le_const
      (.of_forall fun y => ContinuousMap.norm_coe_le_norm (g - h) y)
  exact hi.continuous.comp (ContinuousMap.curry (⟨_, hf⟩ : C(Z × Y, ℝ))).continuous

theorem continuous_kernel : Continuous A.kernel := by
  apply continuous_iff_continuousAt.mpr
  intro z
  refine ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mpr fun g => ?_
  change Tendsto (fun y => ∫ w, g.toContinuousMap w ∂(A.kernel y : Measure (Fin B.d → ℝ)))
    (𝓝 z) (𝓝 (∫ w, g.toContinuousMap w ∂(A.kernel z : Measure (Fin B.d → ℝ))))
  simp_rw [A.kernel_integral]
  exact (integral_family A.R.essentialFaceMeasure
    (fun y u => g (A.project u) * A.tiltDensity y u)
    ((g.continuous.comp (A.project.continuous.comp continuous_snd)).mul
      A.tilt_continuous)).continuousAt

/-- Uniform pullback of a bounded Lipschitz ball. -/
theorem lifted_bound {H : ℝ} (hH : 0 ≤ H) (L : ℝ≥0) :
    ∃ D, 0 ≤ D ∧ ∀ g : C((Fin B.d → ℝ), ℝ), (∀ w ∈ B.W, |g w| ≤ H) →
      LipschitzOnWith L g B.W → Bound A.R.toResolutionAtlas D (A.lifted g) := by
  choose c hc using fun α => (A.R.g_analytic α).contDiffOn_of_completeSpace.exists_lipschitzOnWith
    (n := 1) (by simp) (convex_Icc _ _) isCompact_Icc
  let D := H + ∑ α, (L:ℝ) * c α
  have he : H ≤ D := le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ => by positivity)
  refine ⟨D, hH.trans he, fun g hg hl => ⟨hH.trans he, fun α => ?_, fun α u => ?_⟩⟩
  · refine (ContinuousMap.norm_le _ (hH.trans he)).mpr fun u => ?_
    rw [norm_eq_abs]
    exact (hg _ (A.R.g_mapsTo α u.2)).trans he
  have hd : (L:ℝ) * c α ≤ D :=
    (Finset.single_le_sum (f := fun i => (L:ℝ)*c i) (fun i _ => by positivity)
      (Finset.mem_univ α)).trans (le_add_of_nonneg_left hH)
  let v := A.R.primaryZero α u
  have hv := hl.dist_le_mul _ (A.R.g_mapsTo α u.2) _ (A.R.g_mapsTo α v.2)
  rw [Real.dist_eq] at hv
  refine hv.trans ?_
  calc
    _ ≤ (L:ℝ) * (c α * dist u v) :=
      mul_le_mul_of_nonneg_left ((hc α).dist_le_mul _ u.2 _ v.2) (by positivity)
    _ ≤ _ := by
      rw [← mul_assoc]
      exact mul_le_mul hd (A.R.dist_primaryZero_le α u) dist_nonneg (hH.trans he)

variable {Ω : Type*} {M D β U t H : ℝ} {Xs : ℕ → Ω → X} {x : ℕ × Ω}
  {z : A.R.ChartFunctions}

local notation "K" => excessLoss q B.p B.w₀
local notation "T" => ((Nat.cast (Prod.fst x) : ℝ) * β)
local notation "Kn" => empiricalExcessLoss B.p B.w₀ Xs (Prod.fst x) (Prod.snd x)

private theorem exponent {n b k y e a : ℝ} (hn : 0 ≤ n) (hb : 0 ≤ b)
    (he : √n * (k - y) = a * e) :
    -(n * b * y) = -(n * b * k) + √(n*b) * a * (√b * e) := by
  rw [sqrt_mul hn]
  calc
    _ = -(n * b * k) + √n * (√b)^2 * (√n * (k-y)) := by
      rw [sq_sqrt hb, show √n * b * (√n * (k-y)) = (√n)^2 * b * (k-y) by ring,
        sq_sqrt hn]
      ring
    _ = _ := by rw [he]; ring

variable {A}

private theorem Control.localized (h : A.Control Xs x M D z) (hb : 0 < β)
    (g : C((Fin B.d → ℝ), ℝ)) :
    let f := fun w => g w * exp (-(T * Kn w))
    IntegrableOn (fun w => f w * (A.R.χ w * B.φ w)) B.W ∧
    (∫ w in B.W, f w * (A.R.χ w * B.φ w)) =
      ∑ α, A.R.chartRadialInsertion α 1 0 T ((√β • z) α)
        ((A.R.chartWeightCM * A.lifted g) α) := by
  let f := fun w => g w * exp (-(T * Kn w))
  have hc : ContinuousOn f B.W := g.continuous.continuousOn.mul
    (continuous_exp.comp_continuousOn (continuousOn_const.mul h.valid.cont).neg)
  obtain ⟨C, hC⟩ := B.standing.compact.exists_bound_of_continuousOn hc
  have hm : Measurable f :=
    g.continuous.measurable.mul ((B.measurable_loss Xs x).const_mul _).neg.exp
  obtain ⟨hi, he⟩ := A.R.integral_localized_eq_sum_of_bounded B.standing.compact.measurableSet
    (fun _ => B.prior.nonneg) B.prior_integrable hm (fun α =>
      ⟨C, fun u hu => (norm_eq_abs _).symm.le.trans (hC _ (A.R.g_mapsTo α hu))⟩)
  refine ⟨hi, he.trans (Finset.sum_congr rfl fun α _ => ?_)⟩
  rw [ResolutionAtlas.chartRadialInsertion]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  have hy := h.identity α ⟨u,hu⟩
  simp only [perturbation, A.R.monomial α u hu] at hy
  have he' := exponent (Nat.cast_nonneg x.1) hb.le hy
  rw [Finset.prod_pow_two_mul, sqrt_sq (Finset.prod_nonneg fun j _ =>
    pow_nonneg (hu.1 j) _)] at he'
  simp only [f, A.R.toResolutionAtlas.clamp_of_mem hu, rpow_zero, one_mul, mul_one, Pi.smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, Pi.mul_apply, ContinuousMap.mul_apply,
    ResolutionAtlas.chartWeightCM_apply, he', Finset.prod_pow_two_mul, lifted,
    ResolutionAtlas.toChartFunctions_apply, ContinuousMap.comp_apply, project,
    ContinuousMap.coe_mk]
  ring

/-- Discarding the complement of the resolution cutoff costs
exponentially little, uniformly over the permitted temperatures. -/
private theorem Control.tail (h : A.Control Xs x M D z) (hd : 0 ≤ D)
    (hb : 0 < β) (hu : β ≤ U) (hh : 0 ≤ H)
    (g : C((Fin B.d → ℝ), ℝ)) (hg : ∀ w ∈ B.W, |g w| ≤ H) :
    |normalizedEvidence B.p B.w₀ B.W (⇑g * B.φ) β Xs x.1 x.2 -
      ∑ α, A.R.chartRadialInsertion α 1 0 T ((√β • z) α)
        ((A.R.chartWeightCM * A.lifted g) α)| ≤
      exp (-(A.R.δ/2) * T) * (exp (D*U/2) * H * B.mass) := by
  let f := fun w => g w * exp (-(T * Kn w))
  have hi : IntegrableOn (fun w => f w * B.φ w) B.W :=
    ((g.continuous.continuousOn.mul (continuous_exp.comp_continuousOn
      (continuousOn_const.mul h.valid.cont).neg)).mul B.prior.continuousOn).integrableOn_compact
      B.standing.compact
  obtain ⟨hi', he⟩ := h.localized hb g
  have hn : normalizedEvidence B.p B.w₀ B.W (⇑g * B.φ) β Xs x.1 x.2 =
      ∫ w in B.W, f w * B.φ w := by
    refine integral_congr_ae (.of_forall fun w => ?_)
    simp only [Pi.mul_apply, f]
    ring
  rw [hn, ← he, ← integral_sub hi hi']
  have he' := h.deviation.with_slack B hd hb (by norm_num : (0 : ℝ) < 1/2)
    (z := D*β/2) (by apply le_of_eq; ring)
  have hp := (B.prior_integrable.const_mul (exp (D*U/2)*H)).const_mul
    (exp (-(A.R.δ/2)*T))
  rw [mass, ← integral_const_mul, ← integral_const_mul, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le hp ?_
  filter_upwards [ae_restrict_mem B.standing.compact.measurableSet, he'] with w hw he
  rw [norm_eq_abs]
  have hf := B.prior.nonneg hw
  by_cases hp : B.φ w = 0
  · simp [hp]
  by_cases hk : K w < A.R.δ
  · rw [A.R.χ_eq_one w hw hk, one_mul, sub_self, abs_zero]
    positivity
  have hE : exp (-(T * Kn w)) ≤ exp (-(A.R.δ/2)*T) * exp (D*U/2) := by
    rw [← exp_add, exp_le_exp]
    have h₁ : |T * (Kn w - K w)| ≤ 1/2 * T * K w + D*β/2 := he hp
    linarith only [(abs_le.mp h₁).1, mul_le_mul_of_nonneg_left (not_lt.mp hk)
      (show 0 ≤ T by positivity), mul_le_mul_of_nonneg_left hu hd]
  change |f w * B.φ w - f w * (A.R.χ w * B.φ w)| ≤ _
  rw [← mul_sub, ← one_sub_mul, abs_mul, abs_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (A.R.χ_le_one w)) hf)]
  simp only [f, abs_mul, abs_of_pos (exp_pos _)]
  refine (mul_le_mul (mul_le_mul (hg w hw) hE (exp_pos _).le hh)
    (mul_le_of_le_one_left hf (sub_le_self _ (A.R.χ_nonneg w)))
    (mul_nonneg (sub_nonneg.mpr (A.R.χ_le_one w)) hf) (by positivity)).trans_eq ?_
  ring

variable (A)

private theorem off_chart (C : ℝ) :
    ∀ᶠ t : ℝ in atTop, factor A.R.toResolutionAtlas 0 t *
      (exp (-(A.R.δ / 2) * t) * C) ≤ 1 / log t := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (A.R.rlct + 0 + 1) (A.R.δ / 2) (half_pos A.R.δ_pos)).mul_const |C|
  rw [zero_mul] at h
  filter_upwards [h.eventually_le_const zero_lt_one, eventually_gt_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with t he ht hl
  have ht' := zero_lt_one.trans ht
  rw [le_div_iff₀ (log_pos ht)]
  rw [rpow_add_one ht'.ne'] at he
  unfold factor
  refine le_trans ?_ he
  calc
    _ ≤ t ^ (A.R.rlct + 0) * (exp (-(A.R.δ / 2) * t) * |C|) * t :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le) (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (div_le_self (by positivity) (one_le_pow₀ hl))
          (by positivity))) (log_le_self ht'.le) (log_pos ht).le (by positivity)
    _ = _ := by ring

private theorem sqrt_field (h : Bound A.R.toResolutionAtlas M z) (hu : β ≤ U) :
    Bound A.R.toResolutionAtlas (√U * M) (√β • z) where
  nonneg := mul_nonneg (sqrt_nonneg _) h.nonneg
  norm α := by
    rw [Pi.smul_apply, norm_smul, norm_eq_abs, abs_of_nonneg (sqrt_nonneg _)]
    exact mul_le_mul (sqrt_le_sqrt hu) (h.norm α) (norm_nonneg _) (sqrt_nonneg _)
  variation α u := by
    simp only [Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul, ← mul_sub, abs_mul,
      abs_of_nonneg (sqrt_nonneg _), mul_assoc]
    exact mul_le_mul (sqrt_le_sqrt hu) (h.variation α u) (abs_nonneg _) (sqrt_nonneg _)

/-- Sharp leading term for the empirical integral of an unscaled
location mark. The constants are independent of the sample and of
the mark throughout a fixed bounded Lipschitz ball on W. -/
theorem location_rate (hm : 0 ≤ M) (hd : 0 ≤ D) (U : ℝ) (hh : 0 ≤ H) (L : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (x : ℕ × Ω) (β : ℝ) (z : A.R.ChartFunctions), t = x.1 * β →
      0 < β → β ≤ U → A.Control Xs x M D z →
      ∀ g : C((Fin B.d → ℝ), ℝ), (∀ w ∈ B.W, |g w| ≤ H) → LipschitzOnWith L g B.W →
      |factor A.R.toResolutionAtlas 0 t *
          normalizedEvidence B.p B.w₀ B.W (⇑g * B.φ) β Xs x.1 x.2 -
        (∫ w, g w ∂(A.kernel (√β • z) : Measure (Fin B.d → ℝ))) *
          A.R.limitFunctional 1 (√β • z)| ≤ C / log t := by
  obtain ⟨P, hp, hP⟩ := A.lifted_bound hh L
  obtain ⟨C, hc, hC⟩ := marked_rate A.R.toResolutionAtlas one_pos le_rfl
    (mul_nonneg (sqrt_nonneg U) hm) hp
  refine ⟨1+C, by positivity, ?_⟩
  filter_upwards [A.off_chart (exp (D*U/2) * H * B.mass), hC, eventually_gt_atTop 1]
    with t he ht ht' x β z et hb hu h g hg hl
  subst t
  have hr := ht _ _ (A.sqrt_field h.control hu) (hP g hg hl)
  rw [A.kernel_limit] at hr
  rw [add_div]
  refine (abs_sub_le _ _ _).trans (add_le_add ?_ hr)
  rw [Radial.sum, ← mul_sub, abs_mul, abs_of_pos (factor_pos _ _ ht')]
  exact (mul_le_mul_of_nonneg_left (h.tail hd hb hu hh g hg)
    (factor_pos _ _ ht').le).trans he

private theorem quotient {a u v j z c H : ℝ} (ha : 0 < a) (hv : a ≤ v)
    (hj : |j| ≤ H) (hu : |u - j * z| ≤ c) (hz : |v - z| ≤ c) :
    |u / v - j| ≤ (1+H) * c / a := by
  have hp := ha.trans_le hv
  have hc := (abs_nonneg _).trans hu
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp]
  refine div_le_div₀ (by have := (abs_nonneg _).trans hj; positivity) ?_ ha hv
  rw [show u - v * j = (u - j*z) - j*(v-z) by ring, add_mul, one_mul]
  exact (abs_sub _ _).trans (add_le_add hu ((abs_mul _ _).le.trans
    (mul_le_mul hj hz (abs_nonneg _) ((abs_nonneg _).trans hj))))

/-- Exact ratio for the vendored empirical posterior. No integrability
assumption on the mark is needed for this identity. -/
theorem integral_ratio (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (β : ℝ)
    (g : (Fin B.d → ℝ) → ℝ) :
    ∫ w, g w ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2 =
      normalizedEvidence B.p B.w₀ B.W (g * B.φ) β Xs x.1 x.2 / B.relative β Xs x := by
  rw [B.tilt, integral_expMeasure_eq_ratio _ ((B.measurable_loss Xs x).const_mul _),
    B.prior_integral, B.prior_integral]
  refine congrArg (· / B.relative β Xs x) (integral_congr_ae (.of_forall fun w => ?_))
  simp only [Pi.mul_apply]
  ring

variable [IsProbabilityMeasure q]

private theorem denominator_lower (hd : 0 ≤ D) (U : ℝ) :
    ∃ a > (0 : ℝ), ∀ (x : ℕ × Ω) (β : ℝ) (z : A.R.ChartFunctions), 2 ≤ x.1 * β →
      0 < β → β ≤ U → A.Control Xs x M D z →
      a ≤ factor A.R.toResolutionAtlas 0 (x.1 * β) * B.relative β Xs x := by
  obtain ⟨a, ha, _, _, hb⟩ := (Modification.original B).sandwich
    (Xs := Xs) one_pos one_pos
  refine ⟨exp (-(D*U/2)) * a, by positivity, fun x β z ht hp hu h => ?_⟩
  have ht' : 1 < (x.1 * β) := one_lt_two.trans_le ht
  have hs : 0 < laplaceScale B.lam B.m (x.1 * β) := laplaceScale_pos ht'
  have he := (hb x β D (x.1 * β) h.valid h.deviation hd hp ht (mul_one _).le (mul_one _).ge).1
  rw [A.factor_eq 0 ht', rpow_zero, div_mul_eq_mul_div, one_mul, le_div_iff₀ hs, mul_assoc]
  refine le_trans ?_ he
  apply mul_le_mul_of_nonneg_right _ (mul_pos ha hs).le
  exact exp_le_exp.mpr (neg_le_neg (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left hu hd) (by norm_num)))

/-- Uniform approximation of the actual Bayesian posterior by one
random probability kernel for all positive bounded temperatures
with large effective time. The test and the temperature can be
chosen jointly after observing the field. -/
theorem kernel_rate (hm : 0 ≤ M) (hd : 0 ≤ D) (U H : ℝ) (L : ℝ≥0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      ∀ (x : ℕ × Ω) (β : ℝ) (z : A.R.ChartFunctions), t = x.1 * β →
      0 < β → β ≤ U → A.Control Xs x M D z →
      ∀ g : C((Fin B.d → ℝ), ℝ), (∀ w ∈ B.W, |g w| ≤ H) → LipschitzOnWith L g B.W →
      |(∫ w, g w ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs x.1 x.2) -
        ∫ w, g w ∂(A.kernel (√β • z) : Measure (Fin B.d → ℝ))| ≤ C / log t := by
  obtain ⟨a, ha, hv⟩ := A.denominator_lower (Xs := Xs) (M := M) hd U
  have hp : 0 ≤ max H 1 := le_trans zero_le_one (le_max_right _ _)
  obtain ⟨C, hc, hC⟩ := A.location_rate (Xs := Xs) hm hd U hp L
  refine ⟨(1+max H 1) * C / a, by positivity, ?_⟩
  filter_upwards [hC, eventually_ge_atTop 2] with t ht ht' x β z et hb hu h g hg hl
  have hz := ht x β z et hb hu h 1
    (fun w _ => by simp)
    ((LipschitzWith.const (1:ℝ)).weaken (bot_le : (0:ℝ≥0) ≤ L)).lipschitzOnWith
  simp only [ContinuousMap.coe_one, one_mul, Pi.one_apply, integral_const,
    probReal_univ, one_smul] at hz
  have hj : |∫ w, g w ∂(A.kernel (√β • z) : Measure (Fin B.d → ℝ))| ≤ max H 1 := by
    rw [← norm_eq_abs]
    have hn := norm_integral_le_of_norm_le_const
      ((A.kernel_ae (√β • z)).mono fun w hw => (norm_eq_abs _).le.trans (hg w hw))
    simpa only [probReal_univ, mul_one] using hn.trans
      (mul_le_mul_of_nonneg_right (le_max_left H 1) measureReal_nonneg)
  have hg' := ht x β z et hb hu h g
    (fun w hw => (hg w hw).trans (le_max_left _ _)) hl
  subst t
  have hf := factor_pos A.R.toResolutionAtlas 0 (one_lt_two.trans_le ht')
  have he := quotient ha (hv x β z ht' hb hu h) hj hg' hz
  rw [mul_div_mul_left _ _ hf.ne'] at he
  rw [integral_ratio]
  exact he.trans_eq (by ring)

end Rati.SLT.Phase.Basin.Atlas
