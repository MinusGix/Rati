/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Thermodynamics

/-!
# The radial law behind the fixed-temperature competition

Separate the Gamma variable from the chart by scaling the radial
coordinate. At a specified field z, every temperature now uses the
same real random variable √t z(u) on the product of the essential
face measure and a Gamma law. Its cumulant generating function
encodes the temperature curve. Its first two derivatives at zero
are twice the linear and quadratic WBIC responses.

The construction uses the canonical face measure of SLT.BayesGibbs
and the normalization already determined by volume scaling.
-/

noncomputable section
namespace Rati.SLT.Phase

open MeasureTheory ProbabilityTheory Filter Topology Set Function Real SingularLearningTheory

namespace Thermal

theorem frozen_scale (lam a : ℝ) {β : ℝ} (hp : 0 < β) :
    frozenInner lam β a = β ^ (-lam) * frozenInner lam 1 (√β*a) := by
  let g (t : ℝ) := t^(lam-1) * exp (-t + √t * (√β*a))
  have he : (∫ t in Ioi (0:ℝ), g (β*t)) = β⁻¹ * frozenInner lam 1 (√β*a) := by
    simpa only [mul_zero, smul_eq_mul, frozenInner, one_mul, g] using
      integral_comp_mul_left_Ioi g 0 hp
  have ht : (∫ t in Ioi (0:ℝ), g (β*t)) = β ^ (lam-1) * frozenInner lam β a := by
    rw [frozenInner, ← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioi fun t ht => ?_
    rw [mem_Ioi] at ht
    dsimp only [g]
    rw [mul_rpow hp.le ht.le, sqrt_mul hp.le, mul_assoc]
    congr 2
    rw [show √β * √t * (√β*a) = β * √t * a by
      rw [show √β * √t * (√β*a) = (√β)^2*√t*a by ring, sq_sqrt hp.le]]
  apply mul_left_cancel₀ (rpow_pos_of_pos hp (lam-1)).ne'
  rw [← ht, he, ← mul_assoc, ← rpow_add hp, show lam - 1 + -lam = -1 by ring]
  rw [rpow_neg hp.le, rpow_one]

section Cone
variable {K : Type*} [MetricSpace K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
  (ρ : Measure K) [IsFiniteMeasure ρ] {lam : ℝ}

def ray (z : C(K, ℝ)) (p : K × ℝ) := √p.2 * z p.1

/-- Unnormalised moment, before dividing by the amplitude. -/
theorem ray_moment (hl : 0 < lam) (z : C(K, ℝ)) (k : ℕ) :
    (∫ p, ray z p ^ k * exp (-p.2) ∂cone ρ lam) =
      Gamma (lam + k/2) * ∫ u, z u ^ k ∂ρ := by
  let ν : Measure ℝ := volume.restrict (Ioi 0)
  let a : ℝ := lam + k/2
  let F (t : ℝ) := exp (-t) * t ^ (a-1)
  have ha : 0 < a := by unfold a; positivity
  have hf : ∫ t, F t ∂ν = Gamma a := (Gamma_eq_integral ha).symm
  have hi : Integrable F ν := by
    by_contra hn
    exact (Gamma_pos_of_pos ha).ne' (hf.symm.trans (integral_undef hn))
  have hz : Integrable (fun u => z u ^ k) ρ :=
    Continuous.integrable_of_compactSpace ρ (z.continuous.pow k)
  have hm : Measurable (fun p : K × ℝ => ENNReal.ofReal (p.2 ^ (lam-1))) := by fun_prop
  rw [cone, integral_withDensity_eq_integral_toReal_smul hm
    (.of_forall fun _ => ENNReal.ofReal_lt_top)]
  refine Eq.trans (b := ∫ p, (z p.1)^k * F p.2 ∂ρ.prod ν) (integral_congr_ae ?_) ?_
  · filter_upwards [(Measure.quasiMeasurePreserving_snd (μ := ρ)).ae
      (ae_restrict_mem (μ := volume) (measurableSet_Ioi (a := (0:ℝ))))] with p hp
    change 0 < p.2 at hp
    dsimp only [ray, F, smul_eq_mul]
    rw [ENNReal.toReal_ofReal (by positivity), mul_pow, sqrt_eq_rpow,
      ← rpow_mul_natCast hp.le, show a-1 = lam-1 + (1/2)*k by unfold a; ring,
      rpow_add hp]
    ring
  rw [integral_prod _ (hz.mul_prod hi)]
  simp only [integral_const_mul, hf, integral_mul_const]
  exact mul_comm _ _

end Cone
end Thermal

namespace Basin.Atlas
attribute [local instance] ResolutionAtlas.faceMetric
open Thermal Radial

variable {X : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {B : Basin q} (A : B.Atlas) {β : ℝ}

local notation "T" => Radial.projection A.R.toResolutionAtlas
local notation "ρ" => A.R.essentialFaceMeasure

/-- The probability measure with the chart trace and independent
Gamma radial coordinate. -/
def referenceCone := (cone ρ A.R.rlct).expMeasure Prod.snd

def mark (z : A.R.ChartFunctions) := ray (A.R.chartFieldCM z)

omit [IsProbabilityMeasure q] in
theorem measurable_mark (z : A.R.ChartFunctions) : Measurable (A.mark z) := by
  unfold mark ray
  fun_prop

omit [IsProbabilityMeasure q] in
theorem projection_eq (z : A.R.ChartFunctions) :
    (∫ u, A.R.chartFieldCM z u ∂ρ) = T z :=
  A.R.toResolutionAtlas.integral_essentialFaceMeasure _

theorem weight_eq : (∫ p, exp (-p.2) ∂cone ρ A.R.rlct) = B.amplitude := by
  have he := A.limiting_zero 0 one_pos
  rw [limiting, zero, mgf, Radial.partition_zero] at he
  rw [A.amplitude_eq, ← A.exponents.1, ← he]
  simp [Thermal.statistic, ResolutionAtlas.chartFieldCM]

instance referenceCone_probability : IsProbabilityMeasure A.referenceCone := by
  have ht : SFinite (cone ρ A.R.rlct) := by unfold cone; infer_instance
  have hp := A.weight_eq.symm ▸ B.amplitude_pos
  refine isProbabilityMeasure_expMeasure _ ?_ hp
  by_contra hn
  exact hp.ne' (integral_undef hn)

theorem mark_moment (z : A.R.ChartFunctions) (k : ℕ) :
    (∫ p, A.mark z p ^ k ∂A.referenceCone) =
      Gamma (B.lam + k/2) * T (z^k) / B.amplitude := by
  rw [referenceCone, integral_expMeasure_eq_ratio _ measurable_snd, A.weight_eq, mark,
    ray_moment ρ A.R.rlct_pos, A.exponents.1, ← A.projection_eq]
  rfl

theorem mark_mgf (z : A.R.ChartFunctions) (s : ℝ) :
    mgf (A.mark z) A.referenceCone s = A.R.limitFunctional 1 (s • z) / B.amplitude := by
  rw [mgf, referenceCone, integral_expMeasure_eq_ratio _ measurable_snd, A.weight_eq,
    ← A.limiting_zero _ one_pos, limiting, zero, mgf]
  congr 1
  refine integral_congr_ae (.of_forall fun p => ?_)
  simp only [mark, ray, Thermal.statistic, ResolutionAtlas.chartFieldCM,
    ContinuousMap.coe_mk, Pi.smul_apply, ContinuousMap.smul_apply, smul_eq_mul,
    ← exp_add, one_mul]
  congr 1
  ring

theorem mark_exp (z : A.R.ChartFunctions) (s : ℝ) :
    Integrable (fun p => exp (s * A.mark z p)) A.referenceCone := by
  by_contra hn
  have he := A.mark_mgf z s
  rw [mgf, integral_undef hn] at he
  exact (div_pos (A.R.limitFunctional_pos one_pos _) B.amplitude_pos).ne he

theorem mark_interior (z : A.R.ChartFunctions) (s : ℝ) :
    s ∈ interior (integrableExpSet (A.mark z) A.referenceCone) :=
  mem_interior_iff_mem_nhds.mpr (Eventually.of_forall (A.mark_exp z))

def cumulant (z : A.R.ChartFunctions) := cgf (A.mark z) A.referenceCone

theorem analytic_cumulant (z : A.R.ChartFunctions) (s : ℝ) :
    AnalyticAt ℝ (A.cumulant z) s := analyticAt_cgf (A.mark_interior z s)

theorem linear_cumulant (z : A.R.ChartFunctions) :
    deriv (A.cumulant z) 0 = 2 * A.correction z := by
  have he := A.mark_moment z 1
  simp only [pow_one, Nat.cast_one] at he
  rw [cumulant, deriv_cgf_zero (A.mark_interior z 0), probReal_univ, div_one, he,
    A.correction_eq, A.responseCoefficient_apply]
  ring

theorem quadratic_cumulant (z : A.R.ChartFunctions) :
    iteratedDeriv 2 (A.cumulant z) 0 = 2 * A.varianceForm z := by
  have he := A.mark_moment z 2
  norm_num at he
  rw [cumulant, iteratedDeriv_two_cgf (A.mark_interior z 0), mgf_zero,
    show deriv (cgf (A.mark z) A.referenceCone) 0 = _ from A.linear_cumulant z]
  simp only [zero_mul, exp_zero, mul_one, div_one, he]
  rw [varianceForm, radialSquare]
  ring

theorem cumulant_smul (z : A.R.ChartFunctions) (t s : ℝ) :
    A.cumulant (t • z) s = A.cumulant z (s*t) := by
  rw [cumulant, cumulant, cgf, cgf, mark_mgf, mark_mgf, smul_smul]

theorem cumulant_zero (z : A.R.ChartFunctions) : A.cumulant z 0 = 0 := by
  rw [cumulant, cgf, mgf_zero, log_one]

theorem cumulant_null : A.cumulant 0 = 0 := by
  ext s
  have he := A.cumulant_smul 0 0 s
  rw [smul_zero, mul_zero, A.cumulant_zero] at he
  exact he

theorem scaled_face (hp : 0 < β) (z : A.R.ChartFunctions) :
    A.R.limitFunctional β z =
      β^(-B.lam) * A.R.limitFunctional 1 (√β • z) := by
  rw [← A.limiting_zero _ hp, ← A.limiting_zero _ one_pos, limiting, limiting,
    zero, zero, cone_integral _ A.R.rlct_pos hp, cone_integral _ A.R.rlct_pos one_pos,
    GaussianPosterior.compactD, GaussianPosterior.compactD, ← integral_const_mul]
  refine integral_congr_ae (.of_forall fun u => ?_)
  simp only [ResolutionAtlas.chartFieldCM, ContinuousMap.coe_mk, Pi.smul_apply,
    ContinuousMap.smul_apply, smul_eq_mul, A.exponents.1]
  exact frozen_scale _ _ hp

/-- All positive temperatures use a single radial law. -/
theorem terminal_formula (hp : 0 < β) (z : A.R.ChartFunctions) :
    A.terminal β z = B.lam * log β - log B.amplitude - A.cumulant z (√β) := by
  rw [terminal, A.scaled_face hp, log_mul (rpow_pos_of_pos hp _).ne'
    (A.R.limitFunctional_pos one_pos _).ne', log_rpow hp,
    cumulant, cgf, A.mark_mgf, log_div (A.R.limitFunctional_pos one_pos _).ne'
      B.amplitude_pos.ne']
  ring

theorem terminal_zero (hp : 0 < β) :
    A.terminal β 0 = B.lam * log β - log B.amplitude := by
  rw [terminal_formula _ hp, A.cumulant_null, Pi.zero_apply, sub_zero]

theorem thermal_formula (hp : 0 < β) (z : A.R.ChartFunctions) :
    A.terminalMoment 1 β z = B.lam/β - deriv (A.cumulant z) (√β) / (2*√β) := by
  have hd := (((Real.hasDerivAt_log hp.ne').const_mul B.lam).sub_const (log B.amplitude)).sub
    ((A.analytic_cumulant z (√β)).differentiableAt.hasDerivAt.comp β
      (Real.hasDerivAt_sqrt hp.ne'))
  have he : (fun b => A.terminal b z) =ᶠ[𝓝 β]
      (fun b => B.lam * log b - log B.amplitude - A.cumulant z (√b)) := by
    filter_upwards [lt_mem_nhds hp] with b hb using A.terminal_formula hb z
  rw [← (A.terminal_derivative hp z).deriv, he.deriv_eq]
  have hu := hd.deriv
  simp only [comp_def, one_div, ← div_eq_mul_inv] at hu
  exact hu

theorem thermal_zero (hp : 0 < β) : A.terminalMoment 1 β 0 = B.lam/β := by
  simp [A.thermal_formula hp, A.cumulant_null]

theorem smul_derivative (t s : ℝ) (z : A.R.ChartFunctions) :
    deriv (A.cumulant (t • z)) s = deriv (A.cumulant z) (s*t) * t := by
  have hd := (A.analytic_cumulant z (s*t)).differentiableAt.hasDerivAt.comp s
    ((hasDerivAt_id' s).mul_const t)
  rw [show A.cumulant (t • z) = fun a => A.cumulant z (a*t) from funext (A.cumulant_smul z t)]
  simpa only [one_mul, comp_def] using! hd.deriv

/-- Differentiating along a ray recovers the thermal excess.
Multiplication by the ray coordinate makes the identity valid at 0. -/
theorem ray_derivative (hp : 0 < β) (z : A.R.ChartFunctions) (t : ℝ) :
    t * deriv (fun s => A.terminal β (s • z)) t =
      2*β * (A.terminalMoment 1 β (t • z) - A.terminalMoment 1 β 0) := by
  have he : (fun s => A.terminal β (s • z)) =
      fun s => B.lam * log β - log B.amplitude - A.cumulant z (√β*s) := by
    ext s
    rw [terminal_formula _ hp, cumulant_smul]
  have hd := ((A.analytic_cumulant z (√β*t)).differentiableAt.hasDerivAt.comp t
    ((hasDerivAt_id' t).const_mul (√β))).const_sub (B.lam*log β-log B.amplitude)
  have hd' := hd.deriv
  simp only [comp_apply, mul_one] at hd'
  rw [he, hd', thermal_zero _ hp, A.thermal_formula hp, A.smul_derivative]
  have hpos := sqrt_pos.mpr hp
  field_simp
  rw [sq_sqrt hp.le]
  ring

theorem analytic_ray (hp : 0 < β) (z : A.R.ChartFunctions) (t : ℝ) :
    AnalyticAt ℝ (fun s => A.terminal β (s • z)) t := by
  simp only [A.terminal_formula hp, cumulant_smul]
  exact analyticAt_const.sub ((A.analytic_cumulant _ _).comp (analyticAt_const.mul analyticAt_id))

theorem mark_zero_iff (z : A.R.ChartFunctions) :
    (∀ᵐ p ∂A.referenceCone, A.mark z p = 0) ↔ A.varianceForm z = 0 := by
  rw [varianceForm_zero_iff]
  have hi : Integrable (fun p => (A.mark z p)^2) A.referenceCone := by
    simpa using integrable_pow_mul_exp_of_mem_interior_integrableExpSet (A.mark_interior z 0) 2
  have hv := A.mark_moment z 2
  have he := integral_eq_zero_iff_of_nonneg_ae (.of_forall fun _ => sq_nonneg _) hi
  have hp : 0 < Gamma (B.lam + (2:ℕ)/2) := Gamma_pos_of_pos (by
    have := B.positive_type.1
    positivity)
  rw [hv, div_eq_zero_iff, mul_eq_zero] at he
  simpa only [EventuallyEq, Pi.zero_apply, sq_eq_zero_iff, hp.ne', B.amplitude_pos.ne',
    or_false, false_or] using he.symm

/-- A single temperature on the support rays already detects the
entire quadratic response, including vanishing first-order scores. -/
theorem flat_ray_iff (hp : 0 < β) (z : A.R.ChartFunctions) :
    (∀ t : ℝ, A.terminal β (t • z) = A.terminal β 0) ↔ A.varianceForm z = 0 := by
  constructor
  · intro he
    have hg : A.cumulant z = 0 := by
      ext s
      have hu := he (s / √β)
      rw [A.terminal_zero hp, A.terminal_formula hp, A.cumulant_smul,
        mul_div_cancel₀ _ (sqrt_pos.mpr hp).ne'] at hu
      exact sub_eq_self.mp hu
    have hi := A.quadratic_cumulant z
    simpa [hg, iteratedDeriv_succ, iteratedDeriv_one] using hi.symm
  intro h t
  rw [A.terminal_zero hp, A.terminal_formula hp, A.cumulant_smul, cumulant, cgf, mgf]
  have he : (fun p => exp (√β*t * A.mark z p)) =ᵐ[A.referenceCone] fun _ => (1 : ℝ) := by
    filter_upwards [(A.mark_zero_iff z).mpr h] with p hp'
    simp [hp']
  rw [integral_congr_ae he]
  simp

/-- Scalar law at a field direction. -/
def markLaw (z : A.R.ChartFunctions) := A.referenceCone.map (A.mark z)

/-- Its explicit k-th moment. -/
def radialMoment (z : A.R.ChartFunctions) (k : ℕ) :=
  Gamma (B.lam + k/2) * T (z^k) / B.amplitude

theorem radialMoment_eq (z : A.R.ChartFunctions) (k : ℕ) :
    A.radialMoment z k = iteratedDeriv k (mgf (A.mark z) A.referenceCone) 0 := by
  rw [iteratedDeriv_mgf (A.mark_interior z 0)]
  simp only [zero_mul, exp_zero, mul_one, mark_moment, radialMoment]

variable {C : Basin q} (F : C.Atlas)

/-- The scalar laws are determined by derivatives at zero in all
orders, even for unequal exponents and chart dimensions. -/
theorem moment_law_iff (z : A.R.ChartFunctions) (w : F.R.ChartFunctions) :
    A.radialMoment z = F.radialMoment w ↔ A.markLaw z = F.markLaw w := by
  let f := mgf (A.mark z) A.referenceCone
  let g := mgf (F.mark w) F.referenceCone
  have hf : AnalyticOnNhd ℝ f univ := fun x _ => analyticAt_mgf (A.mark_interior z x)
  have hg : AnalyticOnNhd ℝ g univ := fun x _ => analyticAt_mgf (F.mark_interior w x)
  constructor
  · intro he
    have hd : ∀ k, iteratedDeriv k f 0 = iteratedDeriv k g 0 := fun k =>
      (A.radialMoment_eq z k).symm.trans ((congrFun he k).trans (F.radialMoment_eq w k))
    have h₁ := (hf 0 trivial).hasFPowerSeriesAt
    simp only [hd] at h₁
    have h₂ := (hg 0 trivial).hasFPowerSeriesAt
    have ht : f =ᶠ[𝓝 0] g := by
      filter_upwards [h₁.eventually_hasSum_sub, h₂.eventually_hasSum_sub] with x hx hx'
      exact hx.unique hx'
    have heq : f = g := funext fun _ =>
      hf.eqOn_of_preconnected_of_eventuallyEq hg isPreconnected_univ trivial ht trivial
    have : IsProbabilityMeasure (A.markLaw z) :=
      (Measure.isProbabilityMeasure_map_iff (A.measurable_mark z).aemeasurable).mpr inferInstance
    have : IsProbabilityMeasure (F.markLaw w) :=
      (Measure.isProbabilityMeasure_map_iff (F.measurable_mark w).aemeasurable).mpr inferInstance
    apply Measure.ext_of_charFun
    ext t
    rw [markLaw, markLaw, ← complexMGF_mul_I (A.measurable_mark z).aemeasurable,
      ← complexMGF_mul_I (F.measurable_mark w).aemeasurable]
    exact eqOn_complexMGF_of_mgf heq (A.mark_interior z _)
  intro he
  have ht := congrArg (fun ν => mgf id ν) he
  simp only [markLaw, mgf_id_map (A.measurable_mark z).aemeasurable,
    mgf_id_map (F.measurable_mark w).aemeasurable] at ht
  ext k
  rw [A.radialMoment_eq, F.radialMoment_eq, ht]

theorem cumulant_law_iff (z : A.R.ChartFunctions) (w : F.R.ChartFunctions) :
    A.cumulant z = F.cumulant w ↔ A.markLaw z = F.markLaw w := by
  constructor
  · intro he
    have ht : mgf (A.mark z) A.referenceCone = mgf (F.mark w) F.referenceCone := by
      ext s
      exact log_injOn_pos (mgf_pos (A.mark_exp z s)) (mgf_pos (F.mark_exp w s)) (congrFun he s)
    rw [← A.moment_law_iff F]
    ext k
    rw [A.radialMoment_eq, F.radialMoment_eq, ht]
  intro he
  have ht := congrArg (fun ν => mgf id ν) he
  simp only [markLaw, mgf_id_map (A.measurable_mark z).aemeasurable,
    mgf_id_map (F.measurable_mark w).aemeasurable] at ht
  funext s
  simp only [cumulant, cgf, ht]

/-- Testing one temperature over every scalar multiple of the
field determines the complete radial law. -/
theorem ray_law_iff (hp : 0 < β) (z : A.R.ChartFunctions) (w : F.R.ChartFunctions) :
    (∀ t : ℝ, A.terminal β (t • z) - F.terminal β (t • w) =
      A.terminal β 0 - F.terminal β 0) ↔ A.markLaw z = F.markLaw w := by
  rw [← A.cumulant_law_iff F]
  simp only [A.terminal_zero hp, F.terminal_zero hp, A.terminal_formula hp, F.terminal_formula hp,
    cumulant_smul]
  constructor
  · intro he
    ext s
    have ht := he (s / √β)
    rw [mul_div_cancel₀ _ (sqrt_pos.mpr hp).ne'] at ht
    linarith
  intro he t
  rw [he]
  ring

end Basin.Atlas
end Rati.SLT.Phase
