/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.PopulationScore
import RatiSLT.Tauberian
import Mathlib.Analysis.SpecialFunctions.Gamma.Deriv

/-!
# Hard empirical cutoffs and competition without known exponents

Let t = nβ, with β tending to zero and t diverging. Measure two
sublevels of the empirical negative log likelihood, at heights 1
and 2 above its prior-essential minimum after scaling by t. They
determine a consistent local learning coefficient estimate and a
free energy estimate with vanishing absolute error. No population
minimum, RLCT, multiplicity or amplitude occurs in the estimator.

We also identify the conditional Gamma law of the empirical excess
under the actual Gibbs posterior. Both results follow from Laplace
probes along the same data stream at integer multiples of β.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory Filter Topology Real Set SingularLearningTheory
open scoped ENNReal

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} (B : Basin q)
  {Xs : ℕ → Ω → X} {b : ℕ × Ω → ℝ} {x : ℕ × Ω} {l : Filter (ℕ × Ω)}

local notation "μ" => priorMeasure B.φ B.W
local notation "K" => excessLoss q B.p B.w₀

/-- Scaled empirical excess, potentially negative. -/
def height (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) (w : Fin B.d → ℝ) :=
  x.1 * b x * empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w

/-- Compare a cutoff on the empirical excess to the prior measure. -/
def belowMass (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) (r : ℝ) :=
  (priorMeasure B.φ B.W).real {w | B.height Xs b x w ≤ r}

theorem measurable_height (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :
    Measurable (B.height Xs b x) := (B.measurable_loss Xs x).const_mul _

theorem integral_height (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) (s : ℝ) :
    (∫ w, exp (-(s * B.height Xs b x w)) ∂μ) = B.relative (b x * s) Xs x := by
  rw [B.prior_integral]
  refine setIntegral_congr_fun B.standing.compact.measurableSet fun w _ => ?_
  rw [height]
  ring_nf

variable [IsProbabilityMeasure q]

namespace Tempering

variable {B} (h : B.Tempering Xs l b)
include h

omit [IsProbabilityMeasure q] in
/-- Control of the lower edge holds on the support of the prior,
even at points with no positive population excess. -/
theorem height_bound {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ x in l, ∀ᵐ w ∂μ, -δ ≤ B.height Xs b x w := by
  obtain ⟨ε, hε, he⟩ := h.slack
  filter_upwards [he, h.pos, hε.eventually_le_const hδ, hε.eventually_le_const zero_lt_one]
    with x hx hp hd he'
  obtain ⟨hx, D, hD, hv, hc⟩ := hx
  rw [priorMeasure, ae_withDensity_iff' B.prior_integrable.aemeasurable.ennreal_ofReal]
  filter_upwards [hv.tempered B hD hp hx hc, ae_restrict_mem B.standing.compact.measurableSet]
    with w hw hmem hφ
  have hz : B.φ w ≠ 0 := fun hh => hφ (by simp [hh])
  have hn := mul_nonneg (mul_nonneg (Nat.cast_nonneg x.1) hp.le)
    (B.standing.rfv.excessLoss_nonneg w hmem)
  have hm := mul_le_of_le_one_left hn he'
  unfold height
  linarith only [(abs_le.mp (hw hz)).1, hm, hd]

theorem laplace (s : ℝ) (hs : 0 < s) :
    Tendsto (fun x => B.relative (b x * s) Xs x / laplaceScale B.lam B.m (x.1 * b x)) l
      (𝓝 (B.amplitude * s ^ (-B.lam))) := by
  rw [mul_comm B.amplitude]
  refine ((h.ratio hs).mul h.relative_limit).congr' ?_
  filter_upwards [h.positive] with x hx
  exact div_mul_div_cancel₀ hx.ne'

theorem probes :
    Tauberian.Probes μ (fun x _ => (laplaceScale B.lam B.m (x.1 * b x))⁻¹)
      (B.height Xs b) l B.lam (B.amplitude / Gamma B.lam) := by
  have hg := Gamma_pos_of_pos B.positive_type.1
  refine ⟨B.positive_type.1, (div_pos B.amplitude_pos hg).le, ?_, ?_⟩
  · let : IsFiniteMeasure μ :=
      isFiniteMeasure_withDensity_ofReal B.prior_integrable.hasFiniteIntegral
    filter_upwards [h.height_bound (log_pos (by norm_num : (1:ℝ) < 2)),
      h.scale.eventually_gt_atTop 1] with x hx ht
    exact ⟨integrable_const _, ae_of_all _ fun _ => (inv_pos.mpr (laplaceScale_pos ht)).le,
      B.measurable_height _ _ _, hx⟩
  intro k
  rw [div_mul_cancel₀ _ hg.ne']
  refine (h.laplace _ (by positivity : 0 < (k+1:ℝ))).congr fun x => ?_
  rw [integral_const_mul, integral_height, div_eq_inv_mul]

/-- Scaled empirical sublevels have a sharp constant, including at
misspecified reference distributions. -/
theorem volume_limit {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x => B.belowMass Xs b x r / laplaceScale B.lam B.m (x.1 * b x))
      l (𝓝 (B.amplitude / Gamma (B.lam+1) * r ^ B.lam)) := by
  have ht := h.probes.sublevel hr
  rw [Gamma_add_one B.positive_type.1.ne']
  rw [show B.amplitude / Gamma B.lam * (r ^ B.lam /
    B.lam) = B.amplitude / (B.lam * Gamma B.lam) * r ^ B.lam by ring] at ht
  refine ht.congr fun x => ?_
  rw [setIntegral_const, smul_eq_mul, belowMass, div_eq_mul_inv]

/-- The conditional Gamma law of the training excess in the posterior.
The limit is the Gamma CDF with shape λ and rate one. -/
theorem posterior_cdf (r : ℝ) :
    Tendsto (fun x => (posteriorMeasure B.p B.w₀ B.W B.φ (b x) Xs x.1 x.2).real
      {w | B.height Xs b x w ≤ r}) l
      (𝓝 ((∫ t in Ioc (0:ℝ) r, t ^ (B.lam - 1) * exp (-t)) / Gamma B.lam)) := by
  have ht := h.probes.below (φ := fun _ => 1) continuous_const (fun _ => zero_le_one) r
  simp only [mul_one, mul_assoc] at ht
  simp_rw [integral_const_mul] at ht
  have he := ht.div h.relative_limit B.amplitude_pos.ne'
  rw [div_mul_eq_mul_div, div_right_comm, mul_div_cancel_left₀ _ B.amplitude_pos.ne'] at he
  refine he.congr' ?_
  filter_upwards [h.scale.eventually_gt_atTop 1] with x hx
  have hm : MeasurableSet {w | B.height Xs b x w ≤ r} :=
    measurableSet_le (B.measurable_height _ _ _) measurable_const
  have hv : (∫ w, exp (-B.height Xs b x w) ∂μ) = B.relative (b x) Xs x := by
    simpa only [one_mul, mul_one] using B.integral_height Xs b x 1
  simp only [Pi.div_apply]
  rw [← integral_indicator_one hm, B.tilt, integral_expMeasure_eq_ratio _
      ((B.measurable_loss Xs x).const_mul (x.1 * b x))]
  change _ = (∫ w, {w | B.height Xs b x w ≤ r}.indicator 1 w *
      exp (-B.height Xs b x w) ∂μ) / ∫ w, exp (-B.height Xs b x w) ∂μ
  rw [hv, ← div_eq_inv_mul, div_div_div_cancel_right₀ (laplaceScale_pos hx).ne',
    ← integral_indicator hm (f := fun w => exp (-B.height Xs b x w))]
  congr 1
  apply integral_congr_ae
  exact ae_of_all _ fun w => by simp only [indicator, Pi.one_apply]; split <;> simp

theorem mass_pos {r : ℝ} (hr : 0 < r) :
    ∀ᶠ x in l, 0 < B.belowMass Xs b x r := by
  have hm := B.amplitude_pos
  have hl := B.positive_type.1
  have hp := Gamma_pos_of_pos (show 0 < B.lam + 1 by positivity)
  filter_upwards [(h.volume_limit hr).eventually
    (lt_mem_nhds (show 0 < B.amplitude / Gamma (B.lam+1) * r ^ B.lam by positivity)),
    h.scale.eventually_gt_atTop 1] with x hx hs
  exact (div_pos_iff_of_pos_right (laplaceScale_pos hs)).mp hx

/-- Stability under a moving hard threshold, with no measurability
required of the threshold selection. -/
theorem moving_limit {r : ℝ} (hr : 0 < r) {s : ℕ × Ω → ℝ} (hs : Tendsto s l (𝓝 r)) :
    Tendsto (fun x => B.belowMass Xs b x (s x) / laplaceScale B.lam B.m (x.1 * b x))
      l (𝓝 (B.amplitude / Gamma (B.lam+1) * r ^ B.lam)) := by
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity_ofReal B.prior_integrable.hasFiniteIntegral
  let f := fun u : ℝ => B.amplitude / Gamma (B.lam+1) * u ^ B.lam
  have hc : ContinuousAt f r := continuousAt_const.mul
    (continuousAt_id.rpow_const (Or.inl hr.ne'))
  have hm (x : ℕ × Ω) {a c : ℝ} (ha : a ≤ c) : B.belowMass Xs b x a ≤
      B.belowMass Xs b x c := measureReal_mono (fun _ hw => le_trans hw ha)
  refine tendsto_order.mpr ⟨fun a ha => ?_, fun a ha => ?_⟩
  · have hl : Tendsto f (𝓝[<] r) (𝓝 (f r)) := hc.continuousWithinAt
    obtain ⟨v, ⟨hp, hv⟩, he⟩ := (Eventually.and (p := fun x => x ∈ Ioo 0 r)
      (Ioo_mem_nhdsLT hr) (hl.eventually (lt_mem_nhds ha))).exists
    filter_upwards [hs.eventually (lt_mem_nhds hv), (h.volume_limit hp).eventually
      (lt_mem_nhds he), h.scale.eventually_gt_atTop 1] with x hx ht hu
    exact lt_of_lt_of_le ht (div_le_div_of_nonneg_right (hm x hx.le) (laplaceScale_pos hu).le)
  have hl : Tendsto f (𝓝[>] r) (𝓝 (f r)) := hc.continuousWithinAt
  have hu : ∀ᶠ v in 𝓝[>] r, r < v := self_mem_nhdsWithin
  obtain ⟨v, hv', he⟩ := (hu.and (hl.eventually (gt_mem_nhds ha))).exists
  filter_upwards [hs.eventually (gt_mem_nhds hv'), (h.volume_limit (hr.trans hv')).eventually
    (gt_mem_nhds he), h.scale.eventually_gt_atTop 1] with x hx ht hu
  exact lt_of_le_of_lt (div_le_div_of_nonneg_right (hm x hx.le) (laplaceScale_pos hu).le) ht

end Tempering

/-! ## A calibration using only the empirical likelihood and prior -/

section Observed

variable (Xs b)

/-- Negative log likelihood at the chosen power, without subtracting
a reference which might be unavailable to the statistician. -/
def observed (x : ℕ × Ω) (w : Fin B.d → ℝ) :=
  x.1 * b x * empiricalNegativeLogLikelihood B.p Xs x.1 x.2 w

/-- The essential infimum ignores spurious isolated components
outside the support of the prior. -/
def best (x : ℕ × Ω) := essInf (B.observed Xs b x) μ

def volumeAboveBest (x : ℕ × Ω) (r : ℝ) :=
  (μ).real {w | B.observed Xs b x w ≤ B.best Xs b x + r}

/-- Log slope in the cutoff radius, using two prior volumes. -/
def volumeSlope (x : ℕ × Ω) :=
  log (B.volumeAboveBest Xs b x 2 / B.volumeAboveBest Xs b x 1) / log 2

/-- Free energy estimate from two hard sublevels. -/
def volumeEnergy (x : ℕ × Ω) :=
  B.best Xs b x - log (Gamma (B.volumeSlope Xs b x + 1) * B.volumeAboveBest Xs b x 1)

end Observed

/-- Used to prove consistency. This quantity is absent from all
four preceding statistics. -/
def bestError (Xs : ℕ → Ω → X) (b : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  B.best Xs b x - x.1 * b x * B.fit Xs x

namespace Valid

variable {B} (h : B.Valid Xs x)
include h
omit [IsProbabilityMeasure q]

theorem observed_eq (b : ℕ × Ω → ℝ) {w : Fin B.d → ℝ} (hw : w ∈ B.W) :
    B.observed Xs b x w = x.1 * b x * B.fit Xs x + B.height Xs b x w := by
  rw [observed, height, empiricalExcessLoss_eq_sub h.pos B.standing.mem hw, fit]
  ring

theorem error_lower (b : ℕ × Ω → ℝ) {r : ℝ} (hr : ∀ᵐ w ∂μ, r ≤ B.height Xs b x w) :
    r ≤ B.bestError Xs b x := by
  have : NeZero μ := ⟨B.prior_nonzero⟩
  have hi : ContinuousOn (B.height Xs b x) B.W :=
    continuousOn_const.mul h.cont
  obtain ⟨R, hR⟩ := B.standing.compact.exists_bound_of_continuousOn hi
  have hu : ∀ᵐ w ∂μ, B.observed Xs b x w ≤ x.1 * b x * B.fit Xs x + R := by
    filter_upwards [B.prior_mem] with w hw
    rw [h.observed_eq b hw]
    exact add_le_add_right ((le_norm_self _).trans (hR w hw)) _
  rw [bestError, le_sub_iff_add_le, add_comm]
  apply le_essInf_of_ae_le _ _ (isBoundedUnder_of_eventually_le hu).isCoboundedUnder_ge
  filter_upwards [B.prior_mem, hr] with w hw hwr
  rw [h.observed_eq b hw]
  exact add_le_add_right hwr _

theorem error_upper (b : ℕ × Ω → ℝ) {a r : ℝ} (ha : ∀ᵐ w ∂μ, a ≤ B.height Xs b x w)
    (hr : 0 < B.belowMass Xs b x r) : B.bestError Xs b x ≤ r := by
  have hl : ∀ᵐ w ∂μ, x.1 * b x * B.fit Xs x + a ≤ B.observed Xs b x w := by
    filter_upwards [B.prior_mem, ha] with w hw hw'
    rw [h.observed_eq b hw]
    exact add_le_add_right hw' _
  have he := ae_essInf_le (isBoundedUnder_of_eventually_ge hl)
  have hp : μ {w | B.height Xs b x w ≤ r} ≠ 0 :=
    fun h₀ => hr.ne' ((measureReal_eq_zero_iff (by rw [h₀]; simp)).mpr h₀)
  obtain ⟨w, (hw : B.height Xs b x w ≤ r), hw', hw''⟩ :=
    Measure.exists_mem_of_measure_ne_zero_of_ae hp (ae_restrict_of_ae (he.and B.prior_mem))
  rw [h.observed_eq b hw''] at hw'
  rw [bestError, sub_le_iff_le_add, add_comm]
  exact hw'.trans (add_le_add_right hw _)

theorem rebase (b : ℕ × Ω → ℝ) (r : ℝ) :
    B.volumeAboveBest Xs b x r = B.belowMass Xs b x (B.bestError Xs b x + r) := by
  apply measureReal_congr
  filter_upwards [B.prior_mem] with w hw
  rw [h.observed_eq b hw, bestError]
  constructor <;> intro h <;> linarith

end Valid

namespace Tempering

variable {B} (h : B.Tempering Xs l b)
include h

theorem best_limit : Tendsto (B.bestError Xs b) l (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  intro ε hε
  filter_upwards [h.height_bound (half_pos hε), h.mass_pos (half_pos hε), h.valid]
    with x hx hp hv
  rw [Real.dist_eq, sub_zero, abs_lt]
  exact ⟨lt_of_lt_of_le (by linarith : -ε < -(ε/2)) (hv.error_lower b hx),
    lt_of_le_of_lt (hv.error_upper b hx hp) (half_lt_self hε)⟩

theorem best_volume {r : ℝ} (hr : 0 < r) :
    Tendsto (fun x => B.volumeAboveBest Xs b x r / laplaceScale B.lam B.m (x.1 * b x))
      l (𝓝 (B.amplitude / Gamma (B.lam+1) * r ^ B.lam)) := by
  have hs := h.best_limit.add_const r
  rw [zero_add] at hs
  refine (h.moving_limit hr hs).congr' ?_
  filter_upwards [h.valid] with x hx
  rw [hx.rebase]

theorem volume_ratio {r s : ℝ} (hr : 0 < r) (hs : 0 < s) :
    Tendsto (fun x => B.volumeAboveBest Xs b x r / B.volumeAboveBest Xs b x s)
      l (𝓝 ((r/s) ^ B.lam)) := by
  have hg := Gamma_pos_of_pos (add_pos B.positive_type.1 one_pos)
  have hp := div_pos B.amplitude_pos hg
  have ht := (h.best_volume hr).div (h.best_volume hs) (by positivity)
  rw [mul_div_mul_left _ _ hp.ne', ← div_rpow hr.le hs.le] at ht
  refine ht.congr' ?_
  filter_upwards [h.scale.eventually_gt_atTop 1] with x hx
  exact div_div_div_cancel_right₀ (laplaceScale_pos hx).ne' _ _

/-- The RLCT from two hard cutoff radii on one sample. -/
theorem slope_limit : Tendsto (B.volumeSlope Xs b) l (𝓝 B.lam) := by
  have ht := h.volume_ratio (by norm_num : (0:ℝ) < 2) one_pos
  rw [div_one] at ht
  have hl := (ht.log (by positivity)).div_const (log 2)
  rw [log_rpow (by norm_num : (0:ℝ) < 2), mul_div_cancel_right₀ _
    (log_pos (by norm_num : (1:ℝ) < 2)).ne'] at hl
  exact hl

theorem gamma_volume :
    Tendsto (fun x => Gamma (B.volumeSlope Xs b x + 1) * B.volumeAboveBest Xs b x 1 /
      laplaceScale B.lam B.m (x.1 * b x)) l (𝓝 B.amplitude) := by
  have hp := add_pos B.positive_type.1 one_pos
  have hg := (hasDerivAt_Gamma_of_pos hp).continuousAt.tendsto
  have ht := (hg.comp (h.slope_limit.add_const 1)).mul (h.best_volume one_pos)
  rw [one_rpow, mul_one, mul_div_cancel₀ _ (Gamma_pos_of_pos hp).ne'] at ht
  exact ht.congr fun _ => (mul_div_assoc _ _ _).symm

/-- Absolute, order-one accuracy of the resulting local energy, even
for changing baselines and arbitrarily vanishing relative evidence. -/
theorem volume_energy : Tendsto (fun x =>
    B.volumeEnergy Xs b x - B.energy (b x) Xs x) l (𝓝 0) := by
  have ht := (h.best_limit.sub (h.gamma_volume.log B.amplitude_pos.ne')).sub h.energy_limit
  rw [zero_sub, sub_self] at ht
  refine ht.congr' ?_
  filter_upwards [h.scale.eventually_gt_atTop 1, h.gamma_volume.eventually
    (lt_mem_nhds B.amplitude_pos)] with x hx hv
  have hp := laplaceScale_pos (lam := B.lam) (theta := B.m) hx
  have hc := (div_pos_iff_of_pos_right hp).mp hv
  rw [log_div hc.ne' hp.ne', volumeEnergy, bestError, approximation]
  ring

end Tempering

/-- For every prior reweighting at once, each nonnegative posterior
expectation is recovered to a factor tending to one. The proxies use
only the likelihood, prior and a common power. -/
theorem sublevel_posterior {I : Type*} [Fintype I] [Nonempty I] (D : I → Basin q)
    (h : ∀ i, (D i).Tempering Xs l b) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ x in l, PosteriorBounds (exp ε) (fun i => (D i).volumeEnergy Xs b x)
      (energies D (b x) Xs x) := by
  filter_upwards [eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (((h i).volume_energy.sub (h j).volume_energy).abs).eventually
      (gt_mem_nhds (show |(0:ℝ) - 0| < ε by simpa))] with x hx
  refine posterior_bounds fun i j => ?_
  rw [sub_sub_sub_comm]
  exact (hx i j).le

/-! ## The estimates are sample statistics -/

section Measurability

variable [MeasurableSpace Ω] {P : Measure Ω}

omit [IsProbabilityMeasure q]

private def candidate {Y : Type*} [MeasurableSpace Y] (ν : Measure Y) (g : Ω → Y → ℝ)
    (m : ℕ) (a : ℚ) (ω : Ω) : ℝ :=
  if 0 < ν {y | g ω y < a} then (a:ℝ) else m

/-- Almost sure boundedness of the sections suffices for
measurability of their prior-essential infimum. -/
theorem aemeasurable_minimum {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [SFinite ν]
    [NeZero ν] {g : Ω → Y → ℝ} (hm : Measurable (Function.uncurry g))
    (hb : ∀ᵐ ω ∂P, ∃ R : ℝ, ∀ᵐ y ∂ν, ‖g ω y‖ ≤ R) :
    AEMeasurable (fun ω => essInf (g ω) ν) P := by
  refine aemeasurable_of_tendsto_metrizable_ae (f := fun m ω => ⨅ a, candidate ν g m a ω)
    atTop ?_ ?_
  · intro m
    refine AEMeasurable.iInf (f := fun a => candidate ν g m a) fun a => ?_
    have hc : Measurable (fun ω => ν {y | g ω y < a}) :=
      measurable_measure_prodMk_left (measurableSet_lt hm (measurable_const (a := (a:ℝ))))
    exact (Measurable.ite (measurableSet_lt measurable_const hc)
      measurable_const measurable_const).aemeasurable
  filter_upwards [hb] with ω hω
  obtain ⟨R, hR⟩ := hω
  have hu := isBoundedUnder_of_eventually_le
    (f := ae ν) (u := g ω) (a := R) (hR.mono fun y hy => (le_norm_self _).trans hy)
  have hl := isBoundedUnder_of_eventually_ge
    (f := ae ν) (u := g ω) (a := -R) (hR.mono fun y hy =>
      neg_le.mp ((neg_le_abs _).trans (by simpa only [norm_eq_abs] using hy)))
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (essInf (g ω) ν)] with m hm
  have he (a : ℚ) : essInf (g ω) ν ≤ candidate ν g m a ω := by
    unfold candidate
    split
    next ha =>
      obtain ⟨y, (hy : g ω y < a), h'⟩ := Measure.exists_mem_of_measure_ne_zero_of_ae
        ha.ne' (ae_restrict_of_ae (ae_essInf_le hl))
      exact h'.trans hy.le
    exact hm
  apply le_antisymm (le_ciInf he)
  by_contra! hn
  obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hn
  have hv : 0 < ν {y | g ω y < a} := by
    by_contra! hn'
    have hd : ∀ᵐ y ∂ν, (a:ℝ) ≤ g ω y := by
      rw [ae_iff]
      simp only [not_le]
      exact nonpos_iff_eq_zero.mp hn'
    exact ha.not_ge (le_essInf_of_ae_le _ hd hu.isCoboundedUnder_ge)
  have ht := ciInf_le (f := fun a => candidate ν g m a ω)
    (show BddBelow (Set.range fun a => candidate ν g m a ω) from
      ⟨_, forall_mem_range.mpr he⟩) a
  exact ha'.not_ge (ht.trans_eq (ite_eq_left hv))

theorem observed_measurable (hiid : IsIIDSample q Xs P)
    (b : ℕ × Ω → ℝ) (n : ℕ) (hb : Measurable (fun ω => b (n, ω))) :
    Measurable (fun x : Ω × (Fin B.d → ℝ) => B.observed Xs b (n, x.1) x.2) := by
  refine ((hb.comp measurable_fst).const_mul (n:ℝ)).mul ?_
  change Measurable (fun v : Ω × (Fin B.d → ℝ) =>
    -(∑ i ∈ Finset.range n, log (B.p v.2 (Xs i v.1))) / (n:ℝ))
  refine (Finset.measurable_fun_sum (Finset.range n) (f := fun i (v : Ω × (Fin B.d → ℝ)) =>
    log (B.p v.2 (Xs i v.1))) fun i _ => ?_).neg.div_const _
  exact measurable_log.comp (B.standing.measurable.comp
    (measurable_snd.prodMk ((hiid.measurePreserving i).measurable.comp measurable_fst)))

theorem best_measurable (hiid : IsIIDSample q Xs P)
    {n : ℕ} (hb : Measurable (fun ω => b (n, ω))) :
    AEMeasurable (fun ω => B.best Xs b (n, ω)) P := by
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity_ofReal B.prior_integrable.hasFiniteIntegral
  have : NeZero μ := ⟨B.prior_nonzero⟩
  apply aemeasurable_minimum (g := fun ω => B.observed Xs b (n, ω))
    (B.observed_measurable hiid b n hb)
  filter_upwards [B.ae_valid hiid] with ω hω
  have hc : ContinuousOn (B.observed Xs b (n, ω)) B.W :=
    (continuousOn_const.add (continuousOn_const.mul (hω n).cont)).congr
      (fun _ hw => (hω n).observed_eq b hw)
  obtain ⟨R, hR⟩ := B.standing.compact.exists_bound_of_continuousOn hc
  exact ⟨R, B.prior_mem.mono hR⟩

theorem volume_measurable (hiid : IsIIDSample q Xs P)
    {n : ℕ} (hb : Measurable (fun ω => b (n, ω))) (r : ℝ) :
    AEMeasurable (fun ω => B.volumeAboveBest Xs b (n, ω) r) P := by
  let : IsFiniteMeasure μ :=
    isFiniteMeasure_withDensity_ofReal B.prior_integrable.hasFiniteIntegral
  have hx := B.best_measurable hiid hb
  have hm := B.observed_measurable hiid b n hb
  have he := measurable_measure_prodMk_left (ν := μ) (measurableSet_le hm
    ((hx.measurable_mk.comp measurable_fst).add_const r))
  refine he.ennreal_toReal.aemeasurable.congr ?_
  filter_upwards [hx.ae_eq_mk] with ω hω
  unfold volumeAboveBest
  rw [hω]
  rfl

theorem slope_measurable (hiid : IsIIDSample q Xs P)
    {n : ℕ} (hb : Measurable (fun ω => b (n, ω))) :
    AEMeasurable (fun ω => B.volumeSlope Xs b (n, ω)) P :=
  ((B.volume_measurable hiid hb 2).div (B.volume_measurable hiid hb 1)).log.div_const _

theorem volumeEnergy_measurable (hiid : IsIIDSample q Xs P)
    {n : ℕ} (hb : Measurable (fun ω => b (n, ω))) :
    AEMeasurable (fun ω => B.volumeEnergy Xs b (n, ω)) P := by
  have hg : Measurable Gamma := by
    apply measurable_of_countable_not_continuousAt
    refine (countable_range (fun n : ℕ => -(n:ℝ))).mono fun x hx => ?_
    by_contra hn
    exact hx (differentiableAt_Gamma fun n he => hn ⟨n, he.symm⟩).continuousAt
  exact (B.best_measurable hiid hb).sub (((hg.comp_aemeasurable
    ((B.slope_measurable hiid hb).add_const 1)).mul (B.volume_measurable hiid hb 1)).log)

end Measurability

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Stochastic version on any observation space. The same sample is
used both to center the sublevels and to measure the energy. -/
theorem sublevel_consistent (hiid : IsIIDSample q Xs P)
    (hb : Tendsto b (inProbability P) (𝓝 0))
    (hs : Tendsto (fun x => x.1 * b x) (inProbability P) atTop) :
    TendstoInMeasure P (fun n ω => B.volumeSlope Xs b (n, ω)) atTop (fun _ => B.lam) ∧
    TendstoInMeasure P (fun n ω => B.volumeEnergy Xs b (n, ω) - B.energy (b (n, ω)) Xs (n, ω))
      atTop (fun _ => 0) := by
  have ht := B.tempering hiid hb hs
  exact ⟨tendsto_inProbability_iff.mp ht.slope_limit, tendsto_inProbability_iff.mp ht.volume_energy⟩

/-- Simultaneous version on a finite alphabet. The event of full
measure is independent of the family, the powers and the priors. -/
theorem sublevel_strong [Finite X] [Nonempty X] [MeasurableSingletonClass X]
    (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (B : Basin q) (b : ℕ × Ω → ℝ) (c : ℝ),
      Tendsto (fun n => b (n, ω) * log n) atTop (𝓝 c) →
      Tendsto (fun n => n * b (n, ω)) atTop atTop →
      Tendsto (fun n => B.volumeSlope Xs b (n, ω)) atTop (𝓝 B.lam) ∧
      Tendsto (fun n => B.volumeEnergy Xs b (n, ω) - B.energy (b (n, ω)) Xs (n, ω))
        atTop (𝓝 0) := by
  filter_upwards [ae_tempering_all hiid] with ω hw B b c hb hs
  have ht := hw B b c hb hs
  exact ⟨tendsto_map'_iff.mp ht.slope_limit, tendsto_map'_iff.mp ht.volume_energy⟩

end Rati.SLT.Phase.Basin
