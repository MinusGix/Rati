/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Field
import RatiSLT.Analytic.Radial
import RatiSLT.Analytic.WBIC

/-!
# Laplace moments of the empirical perturbation

We lift the signed radial estimate off the resolution and back to
the original parameter space. A mark g with pullback K^p a has
scaled moment Γ(λ+p) times the same essential-face functional of a,
up to an inverse-logarithmic error. This applies to the signed
mark √n (K - Kₙ) with p = 1/2 and to its product with K.

The constant in the estimate is simultaneous in every effective
sample size above a threshold and every admissible mark. The
off-chart part only requires an almost everywhere bound on the
support of the prior.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory Real Set SingularLearningTheory
open Radial

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  (B : Basin q)

section Population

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
theorem population_eq (t : ℝ) :
    B.population t = ∫ w, exp (-(t * K w)) ∂μ := by
  rw [B.prior_integral]
  change (∫ w in B.W, exp (-(t * 1 * K w)) * B.φ w) = _
  simp only [mul_one]

theorem population_pos (t : ℝ) : 0 < B.population t := by
  rw [B.population_eq]
  simp_rw [← mul_neg]
  apply ProbabilityTheory.mgf_pos' (X := fun w => -K w) B.prior_nonzero
  exact B.integrable_prior (continuous_exp.comp_continuousOn
    (continuousOn_const.mul B.standing.conditionI.continuousOn_K.neg))

end Population

/-- Normalized Laplace moment at the *population* loss. The
integrand g is allowed to depend on the observed sample. -/
def moment (p t : ℝ) (g : (Fin B.d → ℝ) → ℝ) :=
  t ^ p / laplaceScale B.lam B.m t *
    ∫ w in B.W, g w * exp (-(t * excessLoss q B.p B.w₀ w)) * B.φ w

/-- The sign of the centered perturbation is chosen so that it
enters the exponent of the empirical kernel with a plus sign. -/
def perturbation (Xs : ℕ → Ω → X) (x : ℕ × Ω) (w : Fin B.d → ℝ) :=
  √x.1 * (excessLoss q B.p B.w₀ w - empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w)

namespace Atlas

variable {B} (A : B.Atlas)

local notation "K" => excessLoss q B.p B.w₀

/-- The chart factorization, together with uniform controls at the
boundary of each chart and away from the minimizing set. -/
structure Mark (p M D : ℝ) (g : (Fin B.d → ℝ) → ℝ) (a : A.R.ChartFunctions) : Prop where
  measurable : Measurable g
  continuous : ContinuousOn g B.W
  bounded : ∀ᵐ w ∂volume.restrict B.W, B.φ w ≠ 0 → |g w| ≤ D
  pullback : ∀ α (u : cube B.d (A.R.b α)), g (A.R.g α u) = (K (A.R.g α u)) ^ p * a α u
  control : Bound A.R.toResolutionAtlas M a

variable {p M D t : ℝ} {g : (Fin B.d → ℝ) → ℝ} {a : A.R.ChartFunctions}

theorem factor_eq (p : ℝ) (ht : 1 < t) :
    factor A.R.toResolutionAtlas p t = t ^ p / laplaceScale B.lam B.m t := by
  have ht' := zero_lt_one.trans ht
  rw [factor, A.exponents.1, A.exponents.2, laplaceScale,
    ← Nat.cast_pred B.positive_type.2, rpow_natCast, rpow_neg ht'.le, rpow_add ht']
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  ring

private def integrand (g : (Fin B.d → ℝ) → ℝ) (t : ℝ) (w : Fin B.d → ℝ) :=
  g w * exp (-(t * K w))

variable {A}

theorem Mark.localized (h : A.Mark p M D g a) (t : ℝ) :
    IntegrableOn (fun w => integrand (B := B) g t w * (A.R.χ w * B.φ w)) B.W ∧
    (∫ w in B.W, integrand (B := B) g t w * (A.R.χ w * B.φ w)) =
      ∑ α, A.R.chartRadialInsertion α 1 p t 0 (A.R.chartWeightCM α * a α) := by
  have hc : ContinuousOn (integrand (B := B) g t) B.W :=
    h.continuous.mul (continuous_exp.comp_continuousOn
      (continuousOn_const.mul B.standing.conditionI.continuousOn_K).neg)
  obtain ⟨C, hC⟩ := B.standing.compact.exists_bound_of_continuousOn hc
  have hm : Measurable (integrand (B := B) g t) :=
    h.measurable.mul (B.excess_measurable.const_mul _).neg.exp
  obtain ⟨hi, he⟩ := A.R.integral_localized_eq_sum_of_bounded B.standing.compact.measurableSet
    (fun _ => B.prior.nonneg) B.prior_integrable hm (fun α =>
      ⟨C, fun u hu => (norm_eq_abs _).symm.le.trans (hC _ (A.R.g_mapsTo α hu))⟩)
  refine ⟨hi, he.trans (Finset.sum_congr rfl fun α _ => ?_)⟩
  rw [ResolutionAtlas.chartRadialInsertion]
  refine setIntegral_congr_fun measurableSet_Icc fun u hu => ?_
  rw [integrand, h.pullback α ⟨u, hu⟩, A.R.monomial α u hu,
    A.R.toResolutionAtlas.clamp_of_mem hu]
  simp only [ContinuousMap.zero_apply, ContinuousMap.mul_apply, ResolutionAtlas.chartWeightCM_apply,
    mul_one, mul_zero, add_zero]
  ring

private theorem tail_estimate (h : A.Mark p M D g a) (hd : 0 ≤ D) (ht : 0 ≤ t) :
    |(∫ w in B.W, integrand (B := B) g t w * B.φ w) -
        ∑ α, A.R.chartRadialInsertion α 1 p t 0 (A.R.chartWeightCM α * a α)| ≤
      exp (-A.R.δ * t) * (D * B.mass) := by
  have hi : IntegrableOn (fun w => integrand (B := B) g t w * B.φ w) B.W :=
    ((h.continuous.mul (continuous_exp.comp_continuousOn
      (continuousOn_const.mul B.standing.conditionI.continuousOn_K).neg)).mul
      B.prior.continuousOn).integrableOn_compact B.standing.compact
  obtain ⟨hi', he⟩ := h.localized t
  rw [← he, ← integral_sub hi hi']
  have hb := (B.prior_integrable.const_mul D).const_mul (exp (-A.R.δ * t))
  rw [mass, ← integral_const_mul, ← integral_const_mul, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le hb ?_
  filter_upwards [ae_restrict_mem B.standing.compact.measurableSet, h.bounded] with w hw hg
  rw [norm_eq_abs]
  have hf := B.prior.nonneg hw
  by_cases hp : B.φ w = 0
  · simp [hp]
  by_cases hk : K w < A.R.δ
  · rw [A.R.χ_eq_one w hw hk, one_mul, sub_self, abs_zero]
    positivity
  have hE : exp (-(t * K w)) ≤ exp (-A.R.δ * t) := by
    rw [exp_le_exp, neg_mul, mul_comm A.R.δ]
    exact neg_le_neg (mul_le_mul_of_nonneg_left (not_lt.mp hk) ht)
  rw [← mul_sub, ← one_sub_mul, abs_mul, abs_of_nonneg
    (mul_nonneg (sub_nonneg.mpr (A.R.χ_le_one w)) hf), integrand, abs_mul, abs_of_pos (exp_pos _)]
  calc
    _ ≤ D * exp (-A.R.δ * t) * B.φ w :=
      mul_le_mul (mul_le_mul (hg hp) hE (exp_pos _).le hd)
        (mul_le_of_le_one_left hf (sub_le_self _ (A.R.χ_nonneg w)))
        (mul_nonneg (sub_nonneg.mpr (A.R.χ_le_one w)) hf) (by positivity)
    _ = _ := by ring

variable (A)

/-- Every fixed power of effective time absorbs the off-chart
error, uniformly in all marks with the same off-chart bound. -/
theorem power_tail (p D r : ℝ) (hd : 0 ≤ D) :
    ∀ᶠ t : ℝ in atTop, ∀ M g a, A.Mark p M D g a →
      |B.moment p t g - Radial.sum A.R.toResolutionAtlas 1 p t 0 (A.R.chartWeightCM * a)| ≤
        1 / t^r := by
  have hl := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (A.R.rlct + p + r) A.R.δ A.R.δ_pos).mul_const (D * B.mass)
  rw [zero_mul] at hl
  filter_upwards [hl.eventually_le_const zero_lt_one, eventually_gt_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with t he ht hs M g a h
  have ht' := zero_lt_one.trans ht
  have hf := factor_pos A.R.toResolutionAtlas p ht
  rw [moment, ← A.factor_eq p ht, Radial.sum, ← mul_sub, abs_mul, abs_of_pos hf]
  refine (mul_le_mul_of_nonneg_left (tail_estimate h hd ht'.le) hf.le).trans ?_
  rw [le_div_iff₀ (rpow_pos_of_pos ht' _)]
  rw [rpow_add ht'] at he
  have hm : 0 ≤ B.mass := integral_nonneg_of_ae
    ((ae_restrict_mem B.standing.compact.measurableSet).mono fun _ hw => B.prior.nonneg hw)
  apply le_trans _ he
  unfold factor
  refine le_trans (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right (div_le_self (by positivity) (one_le_pow₀ hs))
      (by positivity)) (by positivity)) ?_
  exact le_of_eq (by ring)

omit [IsProbabilityMeasure q] in
private theorem tail_rate (p D : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ t : ℝ in atTop, factor A.R.toResolutionAtlas p t *
      (exp (-A.R.δ * t) * (D * B.mass)) ≤ ε / log t := by
  have h := (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero
    (A.R.rlct + p + 1) A.R.δ A.R.δ_pos).mul_const |D * B.mass|
  rw [zero_mul] at h
  filter_upwards [h.eventually_le_const hε, eventually_gt_atTop 1,
    tendsto_log_atTop.eventually_ge_atTop 1] with t he ht hl
  have ht' := zero_lt_one.trans ht
  rw [le_div_iff₀ (log_pos ht)]
  rw [rpow_add_one ht'.ne'] at he
  unfold factor
  refine le_trans ?_ he
  calc
    _ ≤ t ^ (A.R.rlct + p) * (exp (-A.R.δ * t) * |D * B.mass|) * t :=
      mul_le_mul (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le) (by positivity) |>.trans
        (mul_le_mul_of_nonneg_right (div_le_self (by positivity) (one_le_pow₀ hl))
          (by positivity))) ((log_le_self ht'.le)) (log_pos ht).le (by positivity)
    _ = _ := by ring

variable {A} in
/-- The off-chart term remains negligible after one extra logarithm.
This is needed to distinguish the simple and multiple pole cases. -/
theorem Mark.log_tail (h : A.Mark p M D g a) (hd : 0 ≤ D) :
    Tendsto (fun t => log t * (B.moment p t g -
      Radial.sum A.R.toResolutionAtlas 1 p t 0 (A.R.chartWeightCM * a))) atTop (𝓝 0) := by
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [A.tail_rate p D (half_pos hε), eventually_gt_atTop 1] with t ht hv
  have hp := factor_pos A.R.toResolutionAtlas p hv
  have h₂ := mul_le_mul_of_nonneg_left (tail_estimate h hd (zero_lt_one.trans hv).le) hp.le
  rw [← abs_of_pos hp, ← abs_mul, mul_sub, abs_of_pos hp] at h₂
  rw [Real.dist_eq, sub_zero, abs_mul, abs_of_pos (log_pos hv), moment, ← A.factor_eq p hv,
    Radial.sum, mul_comm (log t)]
  exact ((le_div_iff₀ (log_pos hv)).mp (h₂.trans ht)).trans_lt (half_lt_self hε)

/-- An arbitrary signed insertion with the indicated pullback.
The constant is uniform over all such functions. -/
theorem moment_rate (hp : 0 ≤ p) (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ g a, A.Mark p M D g a →
      |B.moment p t g - Gamma (B.lam + p) * projection A.R.toResolutionAtlas a| ≤
        C / log t := by
  let R := A.R.toResolutionAtlas
  obtain ⟨C, hc, hC⟩ := marked_rate R one_pos hp (le_refl 0) hm
  refine ⟨1 + C, by positivity, ?_⟩
  filter_upwards [hC, A.tail_rate p D zero_lt_one, eventually_gt_atTop 1] with t hc' ht ht' g a hg
  have h₁ := hc' 0 a (Bound.zero R le_rfl) hg.control
  rw [gamma_limit R hp, A.exponents.1] at h₁
  have h₂ := mul_le_mul_of_nonneg_left (tail_estimate hg hd (zero_lt_one.trans ht').le)
    (factor_pos R p ht').le
  rw [← abs_of_pos (factor_pos R p ht'), ← abs_mul, mul_sub, abs_of_pos (factor_pos R p ht')] at h₂
  rw [moment, ← A.factor_eq p ht', add_div]
  exact (abs_sub_le _ (Radial.sum R 1 p t 0 (R.chartWeightCM * a)) _).trans
    (add_le_add (h₂.trans ht) h₁)

private theorem loss_bound : ∃ H : ℝ, 0 ≤ H ∧ ∀ w ∈ B.W, |K w| ≤ H := by
  obtain ⟨H, hH⟩ := B.standing.compact.exists_bound_of_continuousOn
    B.standing.conditionI.continuousOn_K
  exact ⟨|H|, abs_nonneg _, fun w hw =>
    ((norm_eq_abs _).symm.le.trans (hH w hw)).trans (le_abs_self _)⟩

omit [IsProbabilityMeasure q] in
theorem unit : A.Mark 0 1 1 1 1 where
  measurable := measurable_const
  continuous := continuousOn_const
  bounded := by simp
  pullback := by simp
  control := one_bound _

variable {A}

omit [IsProbabilityMeasure q] in
/-- Products of signed observables can be treated on the same resolution,
with orders adding even on the zero faces. -/
theorem Mark.mul {p' M' D' : ℝ} {g' : (Fin B.d → ℝ) → ℝ} {a' : A.R.ChartFunctions}
    (h : A.Mark p M D g a) (h' : A.Mark p' M' D' g' a')
    (hp : 0 ≤ p) (hp' : 0 ≤ p') (hd : 0 ≤ D) :
    A.Mark (p+p') (2 * M * M') (D * D') (g * g') (a * a') where
  measurable := h.measurable.mul h'.measurable
  continuous := h.continuous.mul h'.continuous
  bounded := by
    filter_upwards [h.bounded, h'.bounded] with w hw hv hi
    rw [Pi.mul_apply, abs_mul]
    exact mul_le_mul (hw hi) (hv hi) (abs_nonneg _) hd
  pullback α u := by
    have hk := B.standing.rfv.excessLoss_nonneg _ (A.R.g_mapsTo α u.2)
    simp only [Pi.mul_apply, ContinuousMap.mul_apply, h.pullback, h'.pullback,
      rpow_add_of_nonneg hk hp hp']
    ring
  control := by
    rw [show 2 * M * M' = M' * M + M * M' by ring]
    exact h.control.mul h'.control

theorem Mark.mul_K (h : A.Mark p M D g a) {H : ℝ} (hH : ∀ w ∈ B.W, |K w| ≤ H)
    (hp : 0 ≤ p) (hd : 0 ≤ D) :
    A.Mark (p + 1) M (D * H) (fun w => g w * K w) a where
  measurable := h.measurable.mul B.excess_measurable
  continuous := h.continuous.mul B.standing.conditionI.continuousOn_K
  bounded := by
    filter_upwards [h.bounded, ae_restrict_mem B.standing.compact.measurableSet] with w hw hv he
    rw [abs_mul]
    exact mul_le_mul (hw he) (hH w hv) (abs_nonneg _) hd
  pullback α u := by
    have hk := B.standing.rfv.excessLoss_nonneg _ (A.R.g_mapsTo α u.2)
    rw [h.pullback, rpow_add_of_nonneg hk hp zero_le_one, rpow_one]
    ring
  control := h.control

variable (A)

theorem unit_rate :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop,
      |B.population t / laplaceScale B.lam B.m t -
        Gamma B.lam * projection A.R.toResolutionAtlas 1| ≤ C / log t := by
  obtain ⟨C, hc, hC⟩ := A.moment_rate (le_refl 0) zero_le_one zero_le_one
  refine ⟨C, hc, ?_⟩
  filter_upwards [hC] with t ht
  have h := ht 1 1 A.unit
  simp only [moment, rpow_zero, Pi.one_apply, one_mul, add_zero, one_div] at h
  change |(∫ w in B.W, exp (-(t * 1 * K w)) * B.φ w) / laplaceScale B.lam B.m t -
    Gamma B.lam * projection A.R.toResolutionAtlas 1| ≤ _
  simpa only [mul_one, div_eq_inv_mul] using h

/-- The leading trace mass agrees with the intrinsic Laplace
constant, regardless of the chosen resolution. -/
theorem amplitude_eq : B.amplitude = Gamma B.lam * projection A.R.toResolutionAtlas 1 := by
  obtain ⟨C, _, hC⟩ := A.unit_rate
  have hlim := tendsto_const_nhds (x := C) |>.div_atTop tendsto_log_atTop
  have he := tendsto_iff_norm_sub_tendsto_zero.mpr
    (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _)
      (by simpa only [norm_eq_abs] using hC) hlim :
      Tendsto (fun t => ‖B.population t / laplaceScale B.lam B.m t -
        Gamma B.lam * projection A.R.toResolutionAtlas 1‖) atTop (𝓝 0))
  exact tendsto_nhds_unique B.amplitude_limit he

variable {Xs : ℕ → Ω → X} {x : ℕ × Ω}

/-- A deterministic certificate at a single date, with a bound on the
relative loss deviation and a resolved continuous field. -/
structure Control (Xs : ℕ → Ω → X) (x : ℕ × Ω) (M D : ℝ) (ξ : A.R.ChartFunctions) : Prop where
  valid : B.Valid Xs x
  deviation : B.Deviation Xs x D
  control : Bound A.R.toResolutionAtlas M ξ
  identity : ∀ α (u : cube B.d (A.R.b α)),
    B.perturbation Xs x (A.R.g α u) = √(K (A.R.g α u)) * ξ α u

theorem perturbation_mark (hd : 0 ≤ D) :
    ∃ H : ℝ, 0 ≤ H ∧ ∀ {Ω : Type*} (Xs : ℕ → Ω → X) (x : ℕ × Ω) (ξ : A.R.ChartFunctions),
      A.Control Xs x M D ξ → A.Mark (1/2) M H (B.perturbation Xs x) ξ := by
  obtain ⟨L, hl, hL⟩ := loss_bound (B := B)
  refine ⟨√(D * L), sqrt_nonneg _, fun Xs x ξ h => ?_⟩
  refine ⟨(B.excess_measurable.sub (B.measurable_loss Xs x)).const_mul _,
    continuousOn_const.mul (B.standing.conditionI.continuousOn_K.sub h.valid.cont),
    ?_, ?_, h.control⟩
  · filter_upwards [h.deviation, ae_restrict_mem B.standing.compact.measurableSet] with w hw hv hf
    rw [← sqrt_sq_eq_abs, perturbation, mul_pow, sq_sqrt (Nat.cast_nonneg _), sub_sq_comm]
    exact sqrt_le_sqrt ((hw hf).trans (mul_le_mul_of_nonneg_left
      ((le_abs_self _).trans (hL w hv)) hd))
  intro α u
  rw [h.identity, sqrt_eq_rpow]

/-- Linear coefficient of the expansion in √β. -/
def responseCoefficient : A.R.ChartFunctions →L[ℝ] ℝ :=
  Gamma (B.lam + 1/2) • projection A.R.toResolutionAtlas

omit [IsProbabilityMeasure q] in
theorem responseCoefficient_apply (ξ : A.R.ChartFunctions) :
    A.responseCoefficient ξ =
      Gamma (B.lam + 1/2) * projection A.R.toResolutionAtlas ξ := rfl

omit [IsProbabilityMeasure q] in
theorem responseCoefficient_bound {ξ : A.R.ChartFunctions}
    (h : Bound A.R.toResolutionAtlas M ξ) :
    |A.responseCoefficient ξ| ≤ ‖A.responseCoefficient‖ * M := by
  rw [← norm_eq_abs]
  exact (A.responseCoefficient.le_opNorm ξ).trans (mul_le_mul_of_nonneg_left
    ((pi_norm_le_iff_of_nonneg h.nonneg).mpr h.norm) (norm_nonneg _))

/-- Two successive moments each of the unit mark and the centered
perturbation. Normalizing before the Taylor expansion keeps all
constants independent of the inverse temperature. -/
structure Expansion (Xs : ℕ → Ω → X) (x : ℕ × Ω) (ξ : A.R.ChartFunctions) (t ε : ℝ) : Prop where
  base : |B.moment 0 t 1 - B.amplitude| ≤ ε
  loss : |B.moment 1 t K - B.lam * B.amplitude| ≤ ε
  fluctuation : |B.moment (1/2) t (B.perturbation Xs x) - A.responseCoefficient ξ| ≤ ε
  mixed : |B.moment (1/2 + 1) t (fun w => B.perturbation Xs x w * K w) -
    (B.lam + 1/2) * A.responseCoefficient ξ| ≤ ε

theorem expansion (hm : 0 ≤ M) (hd : 0 ≤ D) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t : ℝ in atTop, ∀ (Xs : ℕ → Ω → X) x ξ,
      A.Control Xs x M D ξ → A.Expansion Xs x ξ t (C / log t) := by
  obtain ⟨H, hH, h⟩ := A.perturbation_mark (M := M) hd
  obtain ⟨L, hl, hL⟩ := loss_bound (B := B)
  obtain ⟨c₀, h₀, r₀⟩ := A.moment_rate (le_refl 0) zero_le_one zero_le_one
  obtain ⟨c₁, h₁, r₁⟩ := A.moment_rate (p := 0 + 1) (by norm_num) zero_le_one
    (mul_nonneg zero_le_one hl)
  obtain ⟨c₂, h₂, r₂⟩ := A.moment_rate (p := 1/2) (by norm_num) hm hH
  obtain ⟨c₃, h₃, r₃⟩ := A.moment_rate (p := 1/2 + 1) (by norm_num) hm (mul_nonneg hH hl)
  refine ⟨c₀ + c₁ + c₂ + c₃, by positivity, ?_⟩
  filter_upwards [r₀, r₁, r₂, r₃, eventually_gt_atTop 1] with t e₀ e₁ e₂ e₃ ht Xs x ξ hx
  have hg := h Xs x ξ hx
  have ht' := (log_pos ht).le
  constructor
  · have he := e₀ _ _ A.unit
    rw [add_zero, ← A.amplitude_eq] at he
    exact he.trans (div_le_div_of_nonneg_right (by linarith) ht')
  · have he := e₁ _ _ (A.unit.mul_K hL le_rfl zero_le_one)
    simp only [Pi.one_apply, one_mul, zero_add, Gamma_add_one B.positive_type.1.ne',
      mul_assoc, ← A.amplitude_eq] at he
    exact he.trans (div_le_div_of_nonneg_right (by linarith) ht')
  · exact (e₂ _ _ hg).trans (div_le_div_of_nonneg_right (by linarith) ht')
  · have he := e₃ _ _ (hg.mul_K hL (by norm_num) hH)
    have hlam := B.positive_type.1
    rw [← add_assoc, Gamma_add_one (show B.lam + 1/2 ≠ 0 by positivity), mul_assoc,
      ← A.responseCoefficient_apply] at he
    exact he.trans (div_le_div_of_nonneg_right (by linarith) ht')

end Atlas
end Rati.SLT.Phase.Basin
