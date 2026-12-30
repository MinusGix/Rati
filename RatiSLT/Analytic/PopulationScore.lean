/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Correction

/-!
# Recovering the WBIC influence without choosing a resolution

At effective size t, average the centered log likelihood of one
observation against the *population* Gibbs posterior. After scaling
by √t/2 this converges to the function that drives the *empirical*
correction. The limit provides a test for symmetry cancellation on
the original parameter space.

We extract a one-observation Lipschitz bound from the same analytic
empirical process as in the free energy theorem. Only an almost sure
bound is needed here. It can depend on the observation.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory Real Filter Set Topology ProbabilityTheory SingularLearningTheory
open Radial
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {q : Measure X}
  {B : Basin q} [IsProbabilityMeasure q]

namespace Atlas

variable (A : B.Atlas)

private def regular (c : ℝ) : Set A.R.ChartFunctions :=
  {f | ∀ α, ∀ u v : cube B.d (A.R.b α), |f α u - f α v| ≤ c * dist u v}

omit [IsProbabilityMeasure q] in
private theorem closed_regular (c : ℝ) : IsClosed (A.regular c) := by
  simp only [regular, ofPred_forall]
  refine isClosed_iInter fun α => isClosed_iInter fun u => isClosed_iInter fun v => ?_
  have h : Continuous (fun f : A.R.ChartFunctions => f α) := continuous_apply α
  exact isClosed_le ((h.eval_const u).sub (h.eval_const v)).abs continuous_const

/-- Almost every observation admits a uniform chart Lipschitz
constant. This bound can depend on the observation. -/
theorem regular_ae : ∀ᵐ x ∂q, ∃ C : ℝ, 0 < C ∧ ∀ α, ∀ u v : cube B.d (A.R.b α),
    |A.innovation x α u - A.innovation x α v| ≤ C * dist u v := by
  have hiid := Stream.iid q
  have hm (i : ℕ) := (hiid.measurePreserving i).measurable
  have hl (i : ℕ) := (hiid.measurePreserving i).map_eq
  obtain ⟨P', hP', ⟨E⟩⟩ := A.L.exists_empiricalProcessLimit_chart hm hl hiid.indep
  rw [ae_iff, ← measureReal_eq_zero_iff]
  refine le_antisymm (le_of_forall_pos_le_add fun ε hε => ?_) measureReal_nonneg
  rw [zero_add]
  obtain ⟨C, hc, hC⟩ := A.L.chartLipschitzTight hm hl hiid.indep E.Ψ_ae_eq ε hε
  let bad := A.innovation ⁻¹' (A.regular C)ᶜ
  have hb : MeasurableSet bad :=
    A.measurable_innovation ((A.closed_regular C).measurableSet.compl)
  refine le_trans (b := q.real bad) (measureReal_mono ?_) ?_
  · exact fun x hx hx' => hx ⟨C, hc, hx'⟩
  rw [measureReal_def, ← (hiid.measurePreserving 0).measure_preimage hb.nullMeasurableSet]
  refine ENNReal.toReal_le_of_le_ofReal hε.le ((measure_mono_ae ?_).trans (hC 1))
  filter_upwards [A.L.toResolvedLikelihood.ae_chartProcess_eq E 1] with ω hω hbad
  change A.field Stream.obs (1, ω) = _ at hω
  simp only [field_eq, Finset.range_one, Finset.sum_singleton, Nat.cast_one,
    sqrt_one, inv_one, one_smul] at hω
  intro hgood
  refine hbad ?_
  rw [hω]
  intro α u v
  simpa only [Pi.neg_apply, ContinuousMap.neg_apply, ResolutionAtlas.toChartFunctions_apply,
    neg_sub_neg, abs_sub_comm] using hgood α v u |>.trans_eq (congrArg (C * ·) (dist_comm _ _))

theorem innovation_bound : ∀ᵐ x ∂q, ∃ M, Bound A.R.toResolutionAtlas M (A.innovation x) := by
  filter_upwards [A.regular_ae] with x hx
  obtain ⟨C, hc, h⟩ := hx
  refine ⟨max ‖A.innovation x‖ C, le_max_of_le_left (norm_nonneg _),
    fun α => le_max_of_le_left (norm_le_pi_norm _ α), fun α u => ?_⟩
  refine (h α u (A.R.primaryZero α u)).trans ?_
  exact (mul_le_mul_of_nonneg_left (A.R.dist_primaryZero_le α u) hc.le).trans
    (mul_le_mul_of_nonneg_right (le_max_right _ _) (Finset.sum_nonneg fun j _ => u.2.1 j))

end Atlas

variable (B)

/-- A centered log likelihood on the original parameter space. -/
def centeredLog (x : X) (w : Fin B.d → ℝ) :=
  excessLoss q B.p B.w₀ w - logDensityRatio B.p B.w₀ x w

/-- The observable giving the coefficient of the WBIC correction. -/
def populationScore (t : ℝ) (x : X) :=
  √t / (2 * B.population t) *
    ∫ w in B.W, B.centeredLog x w * exp (-(t * excessLoss q B.p B.w₀ w)) * B.φ w

namespace Atlas

variable {B} (A : B.Atlas)

/-- A half-order signed mark, valid simultaneously at every t. -/
theorem mark_ae : ∀ᵐ x ∂q, ∃ M D, 0 ≤ D ∧
    A.Mark (1/2) M D (B.centeredLog x) (A.innovation x) := by
  filter_upwards [A.innovation_bound, B.standing.continuousOn, ae_all_iff.mpr A.L.factor]
    with x hx hc hf
  obtain ⟨M, hM⟩ := hx
  have he := B.standing.conditionI.continuousOn_K.sub hc
  obtain ⟨D, hD⟩ := B.standing.compact.exists_bound_of_continuousOn he
  refine ⟨M, |D|, abs_nonneg _, B.excess_measurable.sub
    ((measurable_uncurry_logDensityRatio B.standing.measurable B.w₀).comp
      (measurable_const.prodMk measurable_id)), he, ?_, ?_, hM⟩
  · filter_upwards [ae_restrict_mem B.standing.compact.measurableSet] with w hw _
    exact ((norm_eq_abs _).symm.le.trans (hD w hw)).trans (le_abs_self _)
  intro α u
  rw [centeredLog, hf α u, A.R.monomial α u u.2, Finset.prod_pow_two_mul, ← sqrt_eq_rpow,
    sqrt_sq (Finset.prod_nonneg (fun j _ => pow_nonneg (u.2.1 j) _))]
  simp only [innovation, ContinuousMap.sub_apply, ResolutionAtlas.chartMonomial]
  ring!

/-- Uniformity in effective size for each fixed observation, with a
constant allowed to depend on the observation. -/
theorem moment_ae : ∀ᵐ x ∂q, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
    |B.moment (1/2) t (B.centeredLog x) -
      2 * B.amplitude * A.influence x| ≤ C / log t := by
  filter_upwards [A.mark_ae] with x hx
  obtain ⟨M, D, hD, h⟩ := hx
  obtain ⟨C, hc, hC⟩ := A.moment_rate (by norm_num : (0:ℝ) ≤ 1/2) h.control.nonneg hD
  refine ⟨C, hc, ?_⟩
  filter_upwards [hC] with t ht
  rw [influence, correction_eq, mul_div_cancel₀ _ (by have := B.amplitude_pos; positivity),
    responseCoefficient_apply]
  exact ht _ _ h

private theorem ratio_error {b h u v l C D : ℝ} (hb : 0 < b)
    (hu : |u - 2 * b * h| ≤ C / l) (hv : |v - b| ≤ D / l) (hl : b / 2 ≤ v) :
    |u / (2 * v) - h| ≤ ((C + D * |2 * h|) / b) / l := by
  have hp : 0 < 2 * v := by linarith
  rw [div_sub' hp.ne', abs_div, abs_of_pos hp]
  have he : |u - 2 * v * h| ≤ C / l + D / l * |2 * h| := by
    rw [show u - 2 * v * h = (u - 2 * b * h) - (v - b) * (2 * h) by ring]
    refine (abs_sub _ _).trans (add_le_add hu ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right hv (abs_nonneg _)
  have ht := div_le_div_of_nonneg_right he hb.le
  refine (div_le_div_of_nonneg_left (abs_nonneg _) hb (by linarith : b ≤ 2 * v)).trans
    (ht.trans_eq ?_)
  ring

theorem population_rate : ∀ᵐ x ∂q, ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
    |B.populationScore t x - A.influence x| ≤ C / log t := by
  filter_upwards [A.moment_ae] with x hx
  obtain ⟨C, hc, hC⟩ := hx
  obtain ⟨D, hd, hD⟩ := A.unit_rate
  rw [← A.amplitude_eq] at hD
  have hp := B.amplitude_pos
  refine ⟨(C + D * |2 * A.influence x|) / B.amplitude, by positivity, ?_⟩
  filter_upwards [hC, hD, B.amplitude_limit.eventually
    (le_mem_nhds (half_lt_self hp)), eventually_gt_atTop 1] with t hu hv hv' ht
  have he : B.populationScore t x = B.moment (1/2) t (B.centeredLog x) /
      (2 * (B.population t / laplaceScale B.lam B.m t)) := by
    rw [populationScore, moment, sqrt_eq_rpow, ← mul_div_assoc 2,
      div_mul_eq_mul_div, div_mul_eq_mul_div,
      div_div_div_cancel_right₀ (laplaceScale_pos ht).ne']
  rw [he]
  exact ratio_error hp hu hv hv'

/-- Resolution-independent expression for the signed face integral.
Both measures and both losses in the expression are population
quantities. The observation x is the only free input. -/
theorem influence_limit : ∀ᵐ x ∂q, Tendsto (fun t => B.populationScore t x)
    atTop (𝓝 (A.influence x)) := by
  filter_upwards [A.population_rate] with x hx
  obtain ⟨C, _, hC⟩ := hx
  exact tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
    (Eventually.of_forall fun _ => norm_nonneg _)
    (by simpa only [norm_eq_abs] using hC)
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_log_atTop))

theorem population_iff {C : Basin q} (F : C.Atlas) :
    (∀ᵐ x ∂q, Tendsto (fun t => B.populationScore t x - C.populationScore t x)
      atTop (𝓝 0)) ↔ A.influence =ᵐ[q] F.influence := by
  constructor
  · intro h
    filter_upwards [A.influence_limit, F.influence_limit, h] with x ha hf hx
    exact sub_eq_zero.mp (tendsto_nhds_unique (ha.sub hf) hx)
  intro h
  filter_upwards [A.influence_limit, F.influence_limit, h] with x ha hf hx
  simpa only [hx, sub_self] using ha.sub hf

theorem cancellation_iff :
    (∀ᵐ x ∂q, Tendsto (fun t => B.populationScore t x) atTop (𝓝 0)) ↔
      A.influence =ᵐ[q] 0 := by
  constructor
  · intro h
    filter_upwards [A.influence_limit, h] with x ha hx
    exact tendsto_nhds_unique ha hx
  intro h
  filter_upwards [A.influence_limit, h] with x ha hx
  change A.influence x = 0 at hx
  rwa [hx] at ha

end Atlas

local notation "K" => excessLoss q B.p B.w₀
local notation "μ" => priorMeasure B.φ B.W

omit [IsProbabilityMeasure q] in
theorem prior_integral (g : (Fin B.d → ℝ) → ℝ) :
    ∫ w, g w ∂μ = ∫ w in B.W, g w * B.φ w := by
  rw [priorMeasure, integral_withDensity_eq_integral_toReal_smul₀
    B.prior_integrable.aemeasurable.ennreal_ofReal (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine integral_congr_ae ?_
  filter_upwards [ae_restrict_mem B.standing.compact.measurableSet] with w hw
  rw [ENNReal.toReal_ofReal (B.prior.nonneg hw), smul_eq_mul, mul_comm]

omit [IsProbabilityMeasure q] in
theorem prior_mem : ∀ᵐ w ∂μ, w ∈ B.W :=
  ae_iff.mpr (withDensity_absolutelyContinuous _ _
    (ae_iff.mp (ae_restrict_mem B.standing.compact.measurableSet)))

omit [IsProbabilityMeasure q] in
theorem prior_preserving {T : (Fin B.d → ℝ) → Fin B.d → ℝ}
    (h : MeasurePreserving T) (hm : T ⁻¹' B.W = B.W)
    (he : ∀ w ∈ B.W, B.φ (T w) = B.φ w) : MeasurePreserving T μ μ := by
  have hr := h.restrict_preimage B.standing.compact.measurableSet
  rw [hm] at hr
  refine ⟨h.measurable, ?_⟩
  ext S hS
  rw [Measure.map_apply h.measurable hS, priorMeasure,
    withDensity_apply _ (h.measurable hS), withDensity_apply _ hS]
  have hs := hr.restrict_preimage hS
  have hg := B.prior_integrable.aemeasurable.ennreal_ofReal.restrict (s := S)
  rw [← hs.map_eq] at hg
  conv_rhs => rw [← hs.map_eq, lintegral_map' hg hs.measurable.aemeasurable]
  refine lintegral_congr_ae ?_
  filter_upwards [ae_restrict_of_ae (ae_restrict_mem B.standing.compact.measurableSet)]
    with w hw
  rw [he w hw]

omit [IsProbabilityMeasure q] in
theorem population_eq (t : ℝ) :
    B.population t = ∫ w, exp (-(t * K w)) ∂μ := by
  rw [B.prior_integral]
  change (∫ w in B.W, exp (-(t * 1 * K w)) * B.φ w) = _
  simp only [mul_one]

/-- The first moment of the rescaled population loss. -/
theorem population_moment :
    Tendsto (fun t => t / laplaceScale B.lam B.m t *
      ∫ w, K w * exp (-(t * K w)) ∂μ) atTop (𝓝 (B.lam * B.amplitude)) := by
  obtain ⟨A⟩ := B.has_atlas
  obtain ⟨H, hH⟩ := B.standing.compact.exists_bound_of_continuousOn
    B.standing.conditionI.continuousOn_K
  have hL (w) (hw : w ∈ B.W) : |K w| ≤ |H| :=
    ((norm_eq_abs _).symm.le.trans (hH w hw)).trans (le_abs_self _)
  obtain ⟨C, _, hc⟩ := A.moment_rate (p := 0 + 1) (by norm_num) zero_le_one
    (mul_nonneg zero_le_one (abs_nonneg H))
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_
    ((tendsto_const_nhds (x := C)).div_atTop tendsto_log_atTop)
  filter_upwards [hc] with t ht
  simpa only [B.prior_integral, moment, Pi.one_apply, one_mul, zero_add, rpow_one,
    Gamma_add_one B.positive_type.1.ne', norm_eq_abs, A.amplitude_eq, mul_assoc]
    using ht _ _ (A.unit.mul_K hL le_rfl zero_le_one)

/-- Orbit averaging test. Each map need only preserve the prior
and K. The sum of centered log likelihoods may fail to cancel by a
term bounded by a multiple of K. This term is invisible on the
half-order scale. -/
structure Orbit {I : Type*} [Fintype I] (T : I → (Fin B.d → ℝ) → Fin B.d → ℝ) : Prop where
  prior : ∀ i, MeasurePreserving (T i) μ μ
  invariant : ∀ i, ∀ᵐ w ∂μ, K (T i w) = K w

namespace Orbit

variable {B} {I : Type*} [Fintype I] {T : I → (Fin B.d → ℝ) → Fin B.d → ℝ}
  (h : B.Orbit T)
include h

theorem average (x : X) (hx : ContinuousOn (B.centeredLog x) B.W) (t : ℝ) :
    (∫ w, (∑ i, B.centeredLog x (T i w)) * exp (-(t * K w)) ∂μ) =
      (Fintype.card I : ℝ) * ∫ w, B.centeredLog x w * exp (-(t * K w)) ∂μ := by
  let g (w) := B.centeredLog x w * exp (-(t * K w))
  have hi : Integrable g μ := B.integrable_prior (hx.mul
    (continuous_exp.comp_continuousOn (continuousOn_const.mul
      B.standing.conditionI.continuousOn_K).neg))
  have he (i : I) : ∫ w, g (T i w) ∂μ = ∫ w, g w ∂μ := by
    have hm := hi.aestronglyMeasurable
    rw [← (h.prior i).map_eq] at hm
    exact (integral_map (h.prior i).measurable.aemeasurable hm).symm.trans
      (by rw [(h.prior i).map_eq])
  calc
    _ = ∫ w, ∑ i, g (T i w) ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr h.invariant] with w hw
      simp only [g, hw, Finset.sum_mul]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => show Integrable (fun w => g (T i w)) μ from
        (h.prior i).integrable_comp_of_integrable hi)]
      simp only [he, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
      rfl

/-- Cancellation at a single observation. In particular the orbit
need not be transitive or a group, and the error constant is allowed
to depend on the observation. -/
theorem negligible [Nonempty I] {x : X} (hx : ContinuousOn (B.centeredLog x) B.W)
    {C : ℝ} (he : ∀ᵐ w ∂μ, |∑ i, B.centeredLog x (T i w)| ≤ C * K w) :
    Tendsto (fun t => B.moment (1/2) t (B.centeredLog x)) atTop (𝓝 0) := by
  let N := (Fintype.card I : ℝ)
  have hn : 0 < N := by unfold N; positivity
  have hl := (B.population_moment.const_mul (C / N)).div_atTop
    tendsto_sqrt_atTop
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  simp only [sub_zero, norm_eq_abs]
  refine squeeze_zero' (Eventually.of_forall fun _ => abs_nonneg _) ?_ hl
  filter_upwards [eventually_gt_atTop 1] with t ht
  let J (w) := exp (-(t * K w))
  have hs : 0 < laplaceScale B.lam B.m t := laplaceScale_pos ht
  have hp : 0 < t := one_pos.trans ht
  have hv : N * |∫ w, B.centeredLog x w * J w ∂μ| ≤ C * ∫ w, K w * J w ∂μ := by
    have hk := B.standing.conditionI.continuousOn_K
    rw [← abs_of_pos hn, ← abs_mul]
    conv_rhs => rw [← integral_const_mul]
    change |(Fintype.card I : ℝ) * ∫ w, B.centeredLog x w * exp (-(t * K w)) ∂μ| ≤ _
    rw [← h.average x hx t]
    refine (abs_integral_le_integral_abs).trans
      (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
        (B.integrable_prior (continuousOn_const.mul (hk.mul
          (continuous_exp.comp_continuousOn (continuousOn_const.mul hk).neg)))) ?_)
    filter_upwards [he] with w hw
    rw [abs_mul, abs_of_pos (exp_pos _), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right hw (exp_pos _).le
  rw [moment, ← B.prior_integral, ← sqrt_eq_rpow, abs_mul, abs_of_pos (by positivity :
    0 < √t / laplaceScale B.lam B.m t)]
  refine le_trans (mul_le_mul_of_nonneg_left ((le_div_iff₀' hn).mpr hv)
    (by positivity : 0 ≤ √t / laplaceScale B.lam B.m t)) ?_
  have hz (a b : ℝ) (hb : 0 < b) : √t / b * (C * a / N) = C / N * (t / b * a) / √t := by
    field_simp
    rw [sq_sqrt hp.le]
    ring
  exact (hz _ _ hs).le

theorem cancellation [Nonempty I] (A : B.Atlas)
    (he : ∀ᵐ x ∂q, ∃ C : ℝ, ∀ᵐ w ∂μ,
      |∑ i, B.centeredLog x (T i w)| ≤ C * K w) :
    A.influence =ᵐ[q] 0 := by
  filter_upwards [he, A.moment_ae, B.standing.continuousOn] with x hx hl hc
  obtain ⟨C, hC⟩ := hx
  obtain ⟨D, _, hD⟩ := hl
  have ht : Tendsto (fun t => B.moment (1/2) t (B.centeredLog x))
      atTop (𝓝 (2 * B.amplitude * A.influence x)) :=
    tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa only [norm_eq_abs] using hD)
      ((tendsto_const_nhds (x := D)).div_atTop tendsto_log_atTop))
  have hz := h.negligible (B.standing.conditionI.continuousOn_K.sub hc) hC
  exact (mul_eq_zero.mp (tendsto_nhds_unique ht hz)).resolve_left
    (by have := B.amplitude_pos; positivity)

end Orbit
end Rati.SLT.Phase.Basin
