/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Predictive

/-!
# Predictive moments without a uniform log-loss bound

The posterior has a bounded exponential moment of scaled population
loss after charging the realized empirical fluctuation. A quadratic
Jensen-gap inequality turns this into a comparison of actual Bayes
and Gibbs generalization errors at the two-moment endpoint.

This controls the total cost of within-basin prediction, even when
the basin label is selected after seeing the history. It also gives
a sharp one-step result when the inverse temperature tends to zero.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

namespace LogMoment

/-- The factor exp(-a) lets one estimate the logarithm with just one
exponential moment of the envelope, uniformly in a. -/
private lemma scalar {z a r : ℝ} (ha : 0 ≤ a) (hr : 0 ≤ r) (h : z ^ 2 ≤ a * r) :
    exp (-a) * exp z ≤ 1 + z + 3*a * exp r := by
  have h₀ := (le_add_of_nonneg_right (zero_le_one) : r ≤ r + 1).trans (add_one_le_exp _)
  have h₁ := h.trans (mul_le_mul_of_nonneg_left h₀ ha)
  rcases le_or_gt |z| 1 with hz | hz
  · have ht := Real.abs_exp_sub_one_sub_id_le hz
    apply (mul_le_of_le_one_left (exp_pos z).le
      (exp_le_one_iff.mpr (neg_nonpos.mpr ha))).trans
    linarith [(abs_le.mp ht).2, mul_nonneg ha (exp_pos r).le]
  have h₂ : 1 ≤ a*r := by nlinarith [sq_abs z]
  have h₃ : |z| ≤ a * exp r := by nlinarith [sq_abs z]
  have h₄ : -a + z ≤ r/2 := by
    by_contra! h'
    nlinarith [sq_nonneg (z-a-r/2), mul_nonneg ha hr,
      mul_pos (show 0 < z - (a+r/2) by linarith) (show 0 < z + (a+r/2) by linarith)]
  have h₅ : 1 ≤ 2*a * exp (r/2) := by
    linarith [mul_le_mul_of_nonneg_left (add_one_le_exp (r/2)) ha]
  rw [← exp_add]
  calc
    _ ≤ exp (r/2) := exp_le_exp.mpr h₄
    _ ≤ 2*a * exp r := by
      convert mul_le_mul_of_nonneg_right h₅ (exp_pos (r/2)).le using 1
      · simp
      · rw [mul_assoc _ (exp (r/2)) _, ← exp_add, add_halves]
    _ ≤ _ := by linarith [(abs_le.mp h₃).1]

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsProbabilityMeasure ν]
  {Y R : W → ℝ} {a : ℝ}

theorem lower (hi : Integrable Y ν) (he : Integrable (fun w => exp (Y w)) ν) :
    (∫ w, Y w ∂ν) ≤ log (∫ w, exp (Y w) ∂ν) := by
  let c := ∫ w, Y w ∂ν
  have ht := integral_mono (((hi.sub (integrable_const c)).add (integrable_const (1:ℝ))))
    (he.const_mul (exp (-c))) fun w => by
      change Y w - c + 1 ≤ exp (-c) * exp (Y w)
      rw [← exp_add, add_comm (-c), ← sub_eq_add_neg]
      exact add_one_le_exp _
  rw [integral_add' (hi.sub (integrable_const _)) (integrable_const _),
    integral_sub' hi (integrable_const _),
    integral_const, integral_const, probReal_univ, one_smul, one_smul, integral_const_mul,
    exp_neg, ← div_eq_inv_mul, show (∫ w, Y w ∂ν) - c = 0 from sub_self _,
    zero_add, one_le_div (exp_pos _)] at ht
  have h : exp c ≤ ∫ w, exp (Y w) ∂ν := by unfold c at *; linarith
  exact (le_log_iff_exp_le ((exp_pos _).trans_le h)).mpr h

/-- A single exponential moment bounds the quadratic Jensen gap. -/
theorem gap (hi : Integrable Y ν) (he : Integrable (fun w => exp (Y w)) ν)
    (hm : Integrable (fun w => exp (R w)) ν) (hr : 0 ≤ᵐ[ν] R)
    (hb : (∫ w, exp (R w) ∂ν) ≤ exp 1)
    (ha : 0 ≤ a) (h : ∀ᵐ w ∂ν, Y w ^ 2 ≤ a * R w) :
    log (∫ w, exp (Y w) ∂ν) - (∫ w, Y w ∂ν) ∈ Icc (0 : ℝ) ((1+3*exp 1)*a) := by
  refine ⟨sub_nonneg.mpr (lower hi he), ?_⟩
  have ht := integral_mono_ae (he.const_mul (exp (-a)))
    (((integrable_const (1:ℝ)).add hi).add (hm.const_mul (3*a)))
    ((hr.and h).mono fun _ hh => scalar ha hh.1 hh.2)
  rw [integral_const_mul, integral_add' ((integrable_const _).add hi) (hm.const_mul _),
    integral_add' (integrable_const _) hi, integral_const, probReal_univ, one_smul,
    integral_const_mul] at ht
  have hp : 0 < ∫ w, exp (Y w) ∂ν := by
    simpa [mgf] using mgf_pos (X := Y) (t := 1) (by simpa using he) (μ := ν)
  have hl := log_le_sub_one_of_pos (mul_pos (exp_pos (-a)) hp)
  rw [log_mul (exp_pos _).ne' hp.ne', log_exp] at hl
  linarith [mul_le_mul_of_nonneg_left hb ha]

/-- Normalize an exponential moment at a cost A ≥ 1. -/
theorem normalize {A : ℝ} (hA : 1 ≤ A)
    (he : Integrable (fun w => exp (Y w)) ν)
    (hi : Integrable (fun w => exp (Y w / A)) ν)
    (h : (∫ w, exp (Y w) ∂ν) ≤ exp A) :
    (∫ w, exp (Y w / A) ∂ν) ≤ exp 1 := by
  have ha : 0 < A := one_pos.trans_le hA
  have hs := inv_pos.mpr ha
  have ht := integral_mono (hi.const_mul (exp (-1)))
    ((integrable_const (1-A⁻¹)).add (he.const_mul (A⁻¹*exp (-A)))) fun w => by
      have hu := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-A + Y w))
        (sub_nonneg.mpr (inv_le_one_of_one_le₀ hA)) hs.le (sub_add_cancel _ _)
      simp only [smul_eq_mul, mul_zero, zero_add, mul_add, mul_neg, inv_mul_cancel₀ ha.ne',
        exp_zero, mul_one] at hu
      change exp (-1) * exp (Y w / A) ≤ 1-A⁻¹ + A⁻¹*exp (-A)*exp (Y w)
      rw [← exp_add, mul_assoc, ← exp_add, div_eq_inv_mul]
      exact hu
  rw [integral_const_mul, integral_add' (integrable_const _) (he.const_mul _),
    integral_const, probReal_univ, one_smul, integral_const_mul,
    exp_neg 1, ← div_eq_inv_mul] at ht
  have hh := mul_le_mul_of_nonneg_left h (show 0 ≤ A⁻¹ * exp (-A) by positivity)
  rw [mul_assoc _ _ (exp A), ← exp_add, neg_add_cancel, exp_zero, mul_one] at hh
  exact (div_le_one (exp_pos _)).mp (by linarith)

end LogMoment

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X}
  {B : Basin q} {Xs : ℕ → Ω → X} {n : ℕ} {ω : Ω} {β D A : ℝ}

local notation "K" => excessLoss q B.p B.w₀
local notation "μ" => priorMeasure B.φ B.W
local notation "ν" => posteriorMeasure B.p B.w₀ B.W B.φ β Xs n ω
local notation "Lx" => logDensityRatio B.p B.w₀

theorem posterior_on (B : Basin q) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (β : ℝ) :
    ∀ᵐ w ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs n ω, w ∈ B.W := by
  rw [B.tilt Xs (n, ω)]
  exact ae_expMeasure_of_ae (ae_iff.mpr (withDensity_absolutelyContinuous _ _
    (ae_iff.mp (ae_restrict_mem B.standing.compact.measurableSet))))

/-- One exponential moment charges all fresh likelihood powers
simultaneously. The loss is scaled at the effective sample size. -/
structure Moment (B : Basin q) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (β A : ℝ) : Prop where
  valid : B.Valid Xs (n, ω)
  scale : 0 < (n:ℝ) * β
  cost : 1 ≤ A
  moment : (∫ w, exp (n * β * excessLoss q B.p B.w₀ w / 4 / A)
    ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs n ω) ≤ exp 1

variable [IsProbabilityMeasure q]

theorem exponential_moment (B : Basin q) (Xs : ℕ → Ω → X) :
    ∃ C ≥ (1:ℝ), ∃ T > (0:ℝ), ∀ (n : ℕ) (ω : Ω) (β D : ℝ),
      B.Valid Xs (n, ω) → B.Deviation Xs (n, ω) D → 0 ≤ D → 0 < β → T ≤ n * β →
      B.Moment Xs n ω β (C + 3 * D * β) := by
  obtain ⟨C,hc,T,hh⟩ := B.octave Xs
  refine ⟨1+C, by linarith, max 1 T, by positivity, fun n ω β D hv hd hp hb ht => ?_⟩
  let M := 1+C + 3*D*β
  have hm : 1 ≤ M := by unfold M; linarith [mul_nonneg hp hb.le]
  refine ⟨hv, lt_of_lt_of_le one_pos ((le_max_left _ _).trans ht), hm, ?_⟩
  let := hv.probability β
  have h₀ := B.standing.conditionI.continuousOn_K
  let Y (w) := n * β * excessLoss q B.p B.w₀ w / 4
  have hy : ContinuousOn Y B.W := (continuousOn_const.mul h₀).div_const _
  refine LogMoment.normalize hm
    (hv.posterior_integrable β (continuous_exp.comp_continuousOn hy))
    (hv.posterior_integrable β (continuous_exp.comp_continuousOn (hy.div_const M))) ?_
  apply (hv.exponential_bound (a := 0) hb hd hp hy
    (.of_forall fun w => le_of_eq (by unfold Y; ring))).trans
  have ha := hh (n,ω) β (β/2) D hv hd hp hb ((le_max_right _ _).trans ht)
    ⟨le_rfl, by linarith⟩
  rw [← log_le_log_iff (div_pos (mul_pos (exp_pos _) (hv.positive _))
    (hv.positive _)) (exp_pos _), Real.log_div (mul_pos (exp_pos _) (hv.positive _)).ne'
      (hv.positive _).ne', log_mul (exp_pos _).ne' (hv.positive _).ne', log_exp, log_exp,
      hv.log_relative, hv.log_relative]
  linarith [(abs_le.mp ha).2, mul_nonneg hp hb.le]

/-- The fresh exponent γ need not agree with the training power β.
In particular γ=1 gives the usual Bayes generalization error even
when the posterior is tempered. -/
def lossPower (B : Basin q) (β γ : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  -∫ x, log (∫ w, exp (-(γ * logDensityRatio B.p B.w₀ x w))
    ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs n ω) ∂q

omit [IsProbabilityMeasure q] in
theorem lossPower_one (B : Basin q) (Xs : ℕ → Ω → X) (β : ℝ) :
    B.lossPower β 1 Xs = bayesGeneralizationError q B.p B.w₀ B.W B.φ β Xs := by
  funext n ω
  simp [lossPower, bayesGeneralizationError]

namespace Moment
variable (h : B.Moment Xs n ω β A)
include h

private theorem integrable : Integrable (fun w => n * β * K w / 4 / A) ν :=
  h.valid.posterior_integrable _
    (((continuousOn_const.mul B.standing.conditionI.continuousOn_K).div_const _).div_const _)

private theorem exp_integrable : Integrable (fun w => exp (n * β * K w / 4 / A)) ν :=
  h.valid.posterior_integrable _ (continuous_exp.comp_continuousOn
    (((continuousOn_const.mul B.standing.conditionI.continuousOn_K).div_const _).div_const _))

/-- Deterministic bound on the scaled Gibbs generalization error. -/
theorem gibbs :
    β * B.generalization Xs (n, ω) β ∈ Icc (0 : ℝ) (4*A) := by
  let := h.valid.probability β
  have hn := h.scale
  have ha := one_pos.trans_le h.cost
  have ht := LogMoment.lower h.integrable h.exp_integrable
  have hp : 0 < ∫ w, exp (n * β * K w / 4 / A) ∂ν := by
    have he := h.exp_integrable
    simpa [mgf] using mgf_pos (X := fun w => n * β * K w / 4 / A) (t := 1)
      (by simpa using he) («μ» := ν)
  have hu := ht.trans (log_le_log hp h.moment)
  rw [log_exp, integral_div, integral_div, integral_const_mul, div_le_iff₀ ha] at hu
  have hl : 0 ≤ ∫ w, K w ∂ν :=
    integral_nonneg_of_ae ((B.posterior_on Xs n ω β).mono fun w hw =>
      B.standing.rfv.excessLoss_nonneg w hw)
  unfold generalization gibbsGeneralizationError
  dsimp
  exact ⟨by linarith [mul_nonneg hn.le hl], by linarith⟩

theorem pointwise {x : X} {U : ℝ} (γ : ℝ) (hu : 0 ≤ U)
    (hc : ContinuousOn (Lx x) B.W) (hx : ∀ᵐ w ∂μ, Lx x w ^ 2 ≤ U * K w) :
    log (∫ w, exp (-(γ * Lx x w)) ∂ν) + γ * (∫ w, Lx x w ∂ν) ∈
      Icc (0:ℝ) ((1 + 3 * exp 1) * (4 * A * γ ^ 2 / (n * β)) * U) := by
  let := h.valid.probability β
  have ha := one_pos.trans_le h.cost
  have hp := h.scale
  have hi := h.valid.posterior_integrable β (continuousOn_const.mul hc).neg (g :=
    fun w => -(γ * Lx x w))
  have he := h.valid.posterior_integrable β (continuous_exp.comp_continuousOn
    (continuousOn_const.mul hc).neg) (g := fun w => exp (-(γ * Lx x w)))
  have hr : 0 ≤ᵐ[ν] (fun w => n * β * K w / 4 / A) := by
    filter_upwards [B.posterior_on Xs n ω β] with w hw
    have := B.standing.rfv.excessLoss_nonneg w hw
    exact div_nonneg (div_nonneg (mul_nonneg hp.le this) (by norm_num)) ha.le
  have ht : ∀ᵐ w ∂ν, Lx x w ^ 2 ≤ U * K w := by
    rw [B.tilt Xs (n, ω)]
    exact ae_expMeasure_of_ae hx
  rw [mul_assoc (1 + 3 * exp 1), show γ * (∫ w, Lx x w ∂ν) =
    -(∫ w, -(γ * Lx x w) ∂ν) by rw [integral_neg, integral_const_mul, neg_neg],
    ← sub_eq_add_neg]
  apply LogMoment.gap hi he h.exp_integrable hr h.moment
  · exact mul_nonneg (div_nonneg (by positivity) hp.le) hu
  filter_upwards [ht] with w hw
  rw [neg_sq, mul_pow]
  apply (mul_le_mul_of_nonneg_left hw (sq_nonneg γ)).trans_eq
  obtain ⟨hn,hb⟩ := mul_ne_zero_iff.mp hp.ne'
  field_simp

theorem fubini :
    Integrable (uncurry Lx) (q.prod ν) := by
  let := h.valid.probability β
  obtain ⟨U,hm,hu,hi,he⟩ := B.fresh_envelope
  obtain ⟨M,hM⟩ := B.standing.compact.exists_bound_of_continuousOn
    B.standing.conditionI.continuousOn_K
  have hg := measurable_uncurry_logDensityRatio B.standing.measurable B.w₀
  have hj : Integrable (fun x => U x + |M|) q := hi.add (integrable_const _)
  refine (hj.comp_fst ν).mono' hg.aestronglyMeasurable ?_
  apply (Measure.ae_prod_iff_ae_ae (measurableSet_le hg.norm
    ((hm.add_const _).comp measurable_fst))).mpr
  filter_upwards [he] with x hx
  have hx' : ∀ᵐ w ∂ν, Lx x w ^ 2 ≤ U x * K w := by
    rw [B.tilt Xs (n, ω)]
    exact ae_expMeasure_of_ae hx
  filter_upwards [hx',B.posterior_on Xs n ω β] with w hw hw'
  change ‖Lx x w‖ ≤ U x + |M|
  rw [Real.norm_eq_abs]
  have hb : K w ≤ |M| := (le_abs_self _).trans ((hM w hw').trans (le_abs_self M))
  apply le_of_sq_le_sq _ (by have := hu x; positivity)
  rw [sq_abs]
  linarith only [hw, mul_le_mul_of_nonneg_left hb (hu x).le,
    mul_nonneg (hu x).le (abs_nonneg M), sq_nonneg (U x), sq_nonneg |M|]

theorem comparison {U : X → ℝ} (hu : ∀ x, 0 < U x) (hi : Integrable U q)
    (he : ∀ᵐ x ∂q, ∀ᵐ w ∂μ, Lx x w ^ 2 ≤ U x * K w) (γ : ℝ) :
    n * β * (γ * gibbsGeneralizationError q B.p B.w₀ B.W B.φ β Xs n ω -
      B.lossPower β γ Xs n ω) ∈
        Icc (0 : ℝ) (4 * (1 + 3 * exp 1) * (∫ x, U x ∂q) * γ ^ 2 * A) := by
  let := h.valid.probability β
  let Y (x) := log (∫ w, exp (-(γ * Lx x w)) ∂ν)
  let H (x) := γ * ∫ w, Lx x w ∂ν
  let C := (1 + 3 * exp 1) * (4 * A * γ ^ 2 / (n * β))
  have hp := h.scale
  have hb : ∀ᵐ x ∂q, (Y + H) x ∈ Icc (0:ℝ) (C * U x) := by
    filter_upwards [B.standing.continuousOn,he] with x hc hx
    exact h.pointwise γ (hu x).le hc hx
  have hm : Measurable Y := by
    have hg := measurable_uncurry_logDensityRatio B.standing.measurable B.w₀
    exact ((hg.const_mul γ).neg.exp.stronglyMeasurable.integral_prod_right'
      («ν» := ν)).measurable.log
  have hh : Integrable H q := h.fubini.integral_prod_left.const_mul _
  have ht : Integrable (Y + H) q := (hi.const_mul C).mono_nonneg
    (hm.aestronglyMeasurable.add hh.aestronglyMeasurable)
      (hb.mono (fun _ h => h.1)) (hb.mono (fun _ h => h.2))
  have hy : Integrable Y q := by simpa using ht.sub hh
  have hl : 0 ≤ ∫ x, (Y + H) x ∂q := integral_nonneg_of_ae (hb.mono fun _ h => h.1)
  have hh' := integral_mono_ae ht (hi.const_mul C) (hb.mono fun _ h => h.2)
  have hg : ∫ x, H x ∂q = γ * gibbsGeneralizationError q B.p B.w₀ B.W B.φ β Xs n ω := by
    unfold H
    rw [integral_const_mul, integral_integral_swap h.fubini]
    rfl
  have h₁ : γ * gibbsGeneralizationError q B.p B.w₀ B.W B.φ β Xs n ω -
      B.lossPower β γ Xs n ω = ∫ x, (Y + H) x ∂q := by
    rw [integral_add' hy hh, hg]
    change _ - -(∫ x, Y x ∂q) = _
    ring
  rw [h₁]
  refine ⟨mul_nonneg hp.le hl, (mul_le_mul_of_nonneg_left hh' hp.le).trans_eq ?_⟩
  rw [integral_const_mul]
  unfold C
  obtain ⟨hn,hb⟩ := mul_ne_zero_iff.mp hp.ne'
  field_simp

end Moment

/-- Finite-sample comparison. R bounds the scaled Gibbs error and the
coefficient of the quadratic discrepancy between averaging a log loss
and taking the log loss of the aggregate. -/
structure ErrorBound (B : Basin q) (Xs : ℕ → Ω → X) (x : ℕ × Ω) (β R : ℝ) : Prop where
  gibbs : β * B.generalization Xs x β ∈ Icc (0:ℝ) R
  gap : ∀ γ : ℝ, x.1 * β * (γ * gibbsGeneralizationError q B.p B.w₀ B.W B.φ β Xs x.1 x.2 -
      B.lossPower β γ Xs x.1 x.2) ∈ Icc (0:ℝ) (R * γ^2)

namespace ErrorBound
variable {x : ℕ × Ω} {R : ℝ} (h : B.ErrorBound Xs x β R)
include h

omit [IsProbabilityMeasure q] in
theorem bayes :
    |x.1 * β * bayesGeneralizationError q B.p B.w₀ B.W B.φ β Xs x.1 x.2| ≤ R := by
  have h₁ := h.gap 1
  rw [B.lossPower_one, one_mul, one_pow, mul_one] at h₁
  have h₂ := h.gibbs
  unfold generalization at h₂
  rw [abs_le]
  constructor <;> linarith [h₁.1,h₁.2,h₂.1,h₂.2]

omit [IsProbabilityMeasure q] in
theorem matched (hβ : 0 < β) :
    β * B.generalization Xs x β - x.1 * B.predictiveLoss β Xs x.1 x.2 ∈
      Icc (0:ℝ) (R * β) := by
  have he : β * (β * B.generalization Xs x β - x.1 * B.predictiveLoss β Xs x.1 x.2) =
      x.1 * β * (β * gibbsGeneralizationError q B.p B.w₀ B.W B.φ β Xs x.1 x.2 -
        B.lossPower β β Xs x.1 x.2) := by
    unfold generalization predictiveLoss prediction lossPower
    ring
  exact ⟨nonneg_of_mul_nonneg_right ((h.gap β).1.trans he.ge) hβ,
    le_of_mul_le_mul_left (he.le.trans ((h.gap β).2.trans_eq (by ring))) hβ⟩

omit [IsProbabilityMeasure q] in
theorem predictive (hβ : 0 < β) :
    |x.1 * B.predictiveLoss β Xs x.1 x.2| ≤ R * (1+β) := by
  have hg := h.gibbs
  have hx := h.matched hβ
  have hr := hg.1.trans hg.2
  rw [abs_le]
  constructor <;> linarith [hg.1,hg.2,hx.1,hx.2,mul_nonneg hr hβ.le]

end ErrorBound

/-- No unknown uniform-integrability constant on posterior moments.
The only random cost is the relative deviation D from resolution. -/
theorem error_bound (B : Basin q) (Xs : ℕ → Ω → X) :
    ∃ C > (0 : ℝ), ∃ T > (0 : ℝ), ∀ (x : ℕ × Ω) (β D : ℝ),
      B.Valid Xs x → B.Deviation Xs x D → 0 ≤ D → 0 < β → T ≤ x.1 * β →
      B.ErrorBound Xs x β (C * (1 + D * β)) := by
  obtain ⟨U,_,hu,hi,he⟩ := B.fresh_envelope
  obtain ⟨c,hc,T,ht,hh⟩ := B.exponential_moment Xs
  let M := 4 * (1 + 3 * exp 1) * (∫ x, U x ∂q)
  have hm : 0 ≤ M := mul_nonneg (by positivity) (integral_nonneg fun x => (hu x).le)
  have hc' := one_pos.trans_le hc
  refine ⟨(4+M)*(c+3), by positivity, T, ht, ?_⟩
  rintro ⟨n,ω⟩ β D hv hd hp hb ht'
  have h := hh n ω β D hv hd hp hb ht'
  have ha : c+3*D*β ≤ (c+3)*(1+D*β) := by
    linarith [mul_nonneg hc'.le (mul_nonneg hp hb.le)]
  have hh (a : ℝ) (h₀ : 0 ≤ a) (h₁ : a ≤ 4 + M) :
      a * (c + 3*D*β) ≤ (4+M)*(c+3)*(1+D*β) := by
    rw [mul_assoc (4 + M)]
    exact mul_le_mul h₁ ha (one_pos.trans_le h.cost).le (by positivity)
  refine ⟨⟨h.gibbs.1, h.gibbs.2.trans (hh _ (by norm_num) (by linarith))⟩, fun γ => ?_⟩
  have hw := h.comparison hu hi he γ
  exact ⟨hw.1, hw.2.trans (by
    have hb' := mul_le_mul_of_nonneg_right (hh M hm (by linarith)) (sq_nonneg γ)
    unfold M at *
    linarith only [hb'])⟩

variable {b : ℕ × Ω → ℝ} {l : Filter (ℕ × Ω)}

/-- A fresh-draw prediction monitored at the same power as the
posterior. With cooling its scaled error concentrates at the RLCT,
even for a data-dependent schedule. -/
theorem Tempering.predictive_limit (h : B.Tempering Xs l b) (hb : Tendsto b l (𝓝 0)) :
    Tendsto (fun x => x.1 * B.predictiveLoss (b x) Xs x.1 x.2) l (𝓝 B.lam) := by
  obtain ⟨C,_,T,_,hc⟩ := B.error_bound Xs
  obtain ⟨D,hd,ht⟩ := h.small
  have hg := h.generalization_limit
  have hv := ((ht.const_add 1).const_mul C).mul hb
  rw [mul_zero] at hv
  have ha : Tendsto (fun x => b x * B.generalization Xs x (b x) -
      x.1 * B.predictiveLoss (b x) Xs x.1 x.2) l (𝓝 0) := by
    refine squeeze_zero_norm' ?_ hv
    filter_upwards [h.valid,h.pos,h.scale.eventually_ge_atTop T,hd] with x he hx hT hh
    have hk := (hc x _ _ he hh.2 hh.1 hx hT).matched hx
    rw [Real.norm_eq_abs, abs_of_nonneg hk.1]
    exact hk.2
  simpa only [sub_zero, sub_sub_cancel] using hg.sub ha

section Sampling
variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (B)

omit [IsProbabilityMeasure P] in
theorem predictive_path (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ b : ℕ → ℝ,
      Tendsto (fun n => b n * log (log n)) atTop (𝓝 0) →
      Tendsto (fun n => n * b n) atTop atTop →
      Tendsto (fun n => n * B.predictiveLoss (b n) Xs n ω) atTop (𝓝 B.lam) := by
  filter_upwards [B.tempering_path hiid] with ω hw b hb ht
  let l := Filter.map (fun n : ℕ => (n,ω)) atTop
  have h : Tendsto (fun x : ℕ × Ω => b x.1) l (𝓝 0) := by
    apply tendsto_map'
    have hl := tendsto_log_atTop.comp Profile.log_top
    refine (hb.div_atTop hl).congr' ?_
    filter_upwards [hl.eventually_gt_atTop 0] with n hn
    exact mul_div_cancel_right₀ _ hn.ne'
  exact tendsto_map'_iff.mp ((hw (fun x => b x.1) hb ht).predictive_limit h)

/-- Simultaneous uniform integrability of three one-step errors.
No temperature lower bound is needed once the effective sample size
is large. In particular the choice of temperature can use the data. -/
theorem uniform_prediction (hiid : IsIIDSample q Xs P) {u : ℝ} (hu : 0 < u) :
    ∃ T > (0:ℝ), ∃ Y : ℕ → Ω → ℝ, UniformIntegrable Y 1 P ∧ (∀ n ω, 0 ≤ Y n ω) ∧
      ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → ∀ β ∈ Ioc (0:ℝ) u, T ≤ n * β →
        |n * B.predictiveLoss β Xs n ω| ≤ Y n ω ∧
        |n * β * bayesGeneralizationError q B.p B.w₀ B.W B.φ β Xs n ω| ≤ Y n ω ∧
        |β * B.generalization Xs (n,ω) β| ≤ Y n ω := by
  obtain ⟨D, -, hp, hD, hd⟩ := B.deviation_uniform hiid
  obtain ⟨C,hc,T,ht,he⟩ := B.error_bound Xs
  refine ⟨T, ht, fun n ω => C * (1+u) * (1 + u * D (n,ω)), Uniform.mul (Uniform.add
    (uniformIntegrable_const le_rfl (by simp) (memLp_const _)) (Uniform.mul hD _)) _,
    fun n ω => by have := hp (n,ω); positivity, ?_⟩
  filter_upwards [hd, B.ae_valid hiid] with ω hw hv n hn t ht' hn'
  have h := he (n,ω) t _ (hv n) (hw n hn) (hp _) ht'.1 hn'
  have hi : C * (1+D (n,ω)*t) * (1+t) ≤ C * (1+u) * (1 + u * D (n,ω)) := by
    rw [mul_right_comm, mul_comm (D _)]
    have := hp (n,ω)
    have := ht'.1
    gcongr <;> exact ht'.2
  have hj := (le_mul_of_one_le_right (h.gibbs.1.trans h.gibbs.2)
    (le_add_of_nonneg_right ht'.1.le : 1 ≤ 1+t)).trans hi
  exact ⟨(h.predictive ht'.1).trans hi, h.bayes.trans hj,
    (abs_of_nonneg h.gibbs.1).le.trans (h.gibbs.2.trans hj)⟩

namespace Harmonic

open Sequential.LogAverage
open scoped ENNReal
omit [IsProbabilityMeasure q] [IsProbabilityMeasure P]

/-- Total weight bound for the discrete logarithmic average, including
startup (the real-log and division conventions give weight zero). -/
theorem bound (n : ℕ) :
    (∑ i ∈ Finset.range n, (((i : ℝ) + 1) * log n)⁻¹) ≤ 6 := by
  obtain rfl|rfl|hn : n = 0 ∨ n = 1 ∨ 2 ≤ n := by omega
  · simp
  · simp
  have hn' : (2:ℝ) ≤ n := by exact_mod_cast hn
  have hp : 0 < log n := log_pos (by linarith)
  have h : clock n ≤ 2 * log n := by
    rw [← Nat.cast_ofNat (R := ℝ) (n := 2), ← log_pow]
    exact log_le_log (by positivity) (by nlinarith)
  simp only [mul_inv]
  rw [← Finset.sum_mul, ← div_eq_mul_inv, div_le_iff₀ hp]
  calc
    _ ≤ ∑ i ∈ Finset.range n, 3 * (clock (i+1) - clock i) := by
      refine Finset.sum_le_sum fun i _ => le_trans ?_ (mul_le_mul_of_nonneg_left
        (tick i) (by norm_num : (0:ℝ) ≤ 3))
      rw [← one_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity)]
      linarith [Nat.cast_nonneg (α := ℝ) i]
    _ ≤ _ := by rw [← Finset.mul_sum, Finset.sum_range_sub]; linarith [clock_pos 0]

variable {f Y : ℕ → Ω → ℝ}

/-- The weighted sums of any uniformly integrable sequence are uniformly
integrable when their total absolute weights stay bounded. Here the
weights are the harmonic weights normalized by log n. -/
theorem uniform (h : UniformIntegrable (fun (i : ℕ) ω => ((i : ℝ) + 1) * f i ω) 1 P) :
    UniformIntegrable (fun n ω => (∑ i ∈ Finset.range n, f i ω) / log n) 1 P := by
  let g (i : ℕ) := ((i : ℝ) + 1) • f i
  have hh : UniformIntegrable g 1 P := h
  have step (n : ℕ) (Q : Measure Ω) (c : ℝ≥0∞) (hc : ∀ i, eLpNorm (g i) 1 Q ≤ c) :
      eLpNorm (fun ω => (∑ i ∈ Finset.range n, f i ω) / log n) 1 Q ≤
        ENNReal.ofReal 6 * c := by
    let a (i : ℕ) := (((i : ℝ) + 1) * log n)⁻¹
    have he : (fun ω => (∑ i ∈ Finset.range n, f i ω) / log n) =
        ∑ i ∈ Finset.range n, a i • g i := by
      ext ω
      rw [Finset.sum_apply, Finset.sum_div]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [a, g, Pi.smul_apply, smul_eq_mul, mul_inv, div_eq_mul_inv]
      have hi : 0 < (i:ℝ)+1 := by positivity
      field_simp
    rw [he]
    have ha (i) : 0 ≤ a i := inv_nonneg.mpr
      (mul_nonneg (by positivity) (log_natCast_nonneg n))
    refine (eLpNorm_sum_le le_rfl).trans (le_trans (Finset.sum_le_sum fun i _ =>
      show eLpNorm (a i • g i) 1 Q ≤ ENNReal.ofReal (a i) * c by
        rw [eLpNorm_const_smul, Real.eNorm_of_nonneg (ha i)]
        exact mul_le_mul_right (hc i) _) ?_)
    rw [← Finset.sum_mul, ← ENNReal.ofReal_sum_of_nonneg (fun i _ => ha i)]
    exact mul_le_mul_left (ENNReal.ofReal_le_ofReal (bound n)) _
  refine ⟨unifIntegrable_iff.mpr ?_, lt_of_le_of_lt (iSup_le fun n =>
    step n P _ (fun i => le_iSup (fun j => eLpNorm (g j) 1 P) i))
    (ENNReal.mul_lt_top ENNReal.ofReal_lt_top h.iSup_eLpNorm_lt)⟩
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := unifIntegrable_iff.mp h.unifIntegrable (ε / ENNReal.ofReal 6)
    (ENNReal.div_pos hε.ne' ENNReal.ofReal_ne_top)
  exact ⟨δ,hδ,fun n s hs => (step n _ _ (fun i => hd i s hs)).trans_eq
    (ENNReal.mul_div_cancel (by norm_num) ENNReal.ofReal_ne_top)⟩

/-- A random envelope valid at late dates suffices. The finitely many
initial dates only need integrability. -/
theorem scaled (hi : ∀ n, Integrable (f n) P) (hu : UniformIntegrable Y 1 P)
    (hp : ∀ n ω, 0 ≤ Y n ω)
    (he : ∀ᶠ (n : ℕ) in atTop, ∀ᵐ ω ∂P, |(n : ℝ) * f n ω| ≤ Y n ω) :
    UniformIntegrable (fun (i : ℕ) ω => ((i : ℝ) + 1) * f i ω) 1 P := by
  obtain ⟨N,hN⟩ := eventually_atTop.1 (he.and (eventually_gt_atTop 0))
  let A (ω) := ∑ i ∈ Finset.range N, |((i : ℝ) + 1) * f i ω|
  have hA : Integrable A P := integrable_finsetSum _ fun i _ =>
    ((hi i).const_mul _).abs
  let Z (n : ℕ) (ω : Ω) := A ω + 2 * Y n ω
  have hz : UniformIntegrable Z 1 P := Uniform.add
    (uniformIntegrable_const le_rfl (by simp) (memLp_one_iff_integrable.mpr hA)) (Uniform.mul hu 2)
  let g (n : ℕ) (ω : Ω) := ((n:ℝ)+1)*f n ω
  have hm (n) : AEStronglyMeasurable (g n) P := ((hi n).const_mul _).aestronglyMeasurable
  have hb (n) : ∀ᵐ ω ∂P, ‖g n ω‖ ≤ ‖Z n ω‖ := by
    simp only [Real.norm_eq_abs]
    by_cases hn : n < N
    · refine .of_forall fun ω => le_trans ?_ (le_abs_self _)
      exact le_add_of_le_of_nonneg (Finset.single_le_sum (f := fun (i : ℕ) => |((i : ℝ) + 1)*f i ω|)
        (fun i _ => abs_nonneg _) (Finset.mem_range.mpr hn)) (mul_nonneg (by norm_num) (hp _ _))
    obtain ⟨hb,hp⟩ := hN n (le_of_not_gt hn)
    have hp' : (1:ℝ) ≤ n := by exact_mod_cast hp
    filter_upwards [hb] with ω hw
    refine le_trans ?_ (le_abs_self _)
    have ha : 0 ≤ A ω := Finset.sum_nonneg (fun i _ => abs_nonneg _)
    refine le_add_of_nonneg_of_le ha (le_trans ?_
      (mul_le_mul_of_nonneg_left hw (by norm_num : (0:ℝ) ≤ 2)))
    dsimp only [g]
    rw [abs_mul, abs_mul, abs_of_pos (by positivity : (0:ℝ) < n+1),
      abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n), ← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
  refine ⟨unifIntegrable_iff.mpr ?_, lt_of_le_of_lt (iSup_mono fun n =>
    eLpNorm_mono_ae (hm n) (hb n)) hz.iSup_eLpNorm_lt⟩
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := unifIntegrable_iff.mp hz.unifIntegrable ε hε
  exact ⟨δ,hδ,fun n s hs => (eLpNorm_mono_ae (hm n).restrict
    (ae_restrict_of_ae (hb n))).trans (hd n s hs)⟩

/-- Integrable costs with a uniformly integrable envelope after
multiplication by time can accumulate only logarithmically in mean. -/
theorem budget (hi : ∀ n, Integrable (f n) P) (hu : UniformIntegrable Y 1 P)
    (hp : ∀ n ω, 0 ≤ Y n ω)
    (he : ∀ᶠ (n : ℕ) in atTop, ∀ᵐ ω ∂P, |(n : ℝ) * f n ω| ≤ Y n ω) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 < n →
      ∑ i ∈ Finset.range n, (∫ ω, |f i ω| ∂P) ≤ C * log n := by
  have hi' (n) := (hi n).abs
  have hz := uniform (scaled (f := fun i ω => |f i ω|) hi' hu hp (by
    filter_upwards [he] with n hn
    filter_upwards [hn] with ω hw
    simpa only [abs_mul, abs_abs] using hw))
  obtain ⟨C,hc,h⟩ := Uniform.bounded hz
  refine ⟨C,hc,fun n hn => ?_⟩
  have hlog : 0 < log n := log_pos (by exact_mod_cast hn)
  have hd := h n
  have hi'' : Integrable (fun ω => (∑ i ∈ Finset.range n, |f i ω|) / log n) P :=
    (integrable_finsetSum _ fun i _ => hi' i).div_const _
  have hh := (integral_mono hi'' hi''.abs (fun _ => le_abs_self _)).trans hd
  rw [integral_div, integral_finsetSum _ (fun i _ => hi' i)] at hh
  exact (div_le_iff₀ hlog).mp hh

theorem vitali [IsProbabilityMeasure P] {L : ℝ}
    (hm : ∀ n, AEStronglyMeasurable (f n) P) (hu : UnifIntegrable f 1 P)
    (hl : TendstoInMeasure P f atTop (fun _ => L)) :
    Tendsto (fun n => ∫ ω, |f n ω - L| ∂P) atTop (𝓝 0) := by
  have hh := tendsto_Lp_finite_of_tendstoInMeasure le_rfl ENNReal.one_ne_top
    hm (memLp_const L) hu hl
  have ht := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hh
  rw [ENNReal.toReal_zero] at ht
  refine ht.congr fun n => ?_
  let F (ω : Ω) := f n ω - L
  have hf : AEStronglyMeasurable F P :=
    (hm n).sub aestronglyMeasurable_const
  change (eLpNorm F 1 P).toReal = ∫ ω, |F ω| ∂P
  simp_rw [← Real.norm_eq_abs]
  rw [integral_norm_eq_lintegral_eNorm hf, eLpNorm_one_eq_lintegral_eNorm hf]

/-- Upgrade an almost sure logarithmic law to convergence in mean
absolute error. Signed summands and dependent histories are allowed. -/
theorem mean [IsProbabilityMeasure P] {L : ℝ}
    (hi : ∀ n, Integrable (f n) P) (hu : UniformIntegrable Y 1 P)
    (hp : ∀ n ω, 0 ≤ Y n ω)
    (he : ∀ᶠ (n : ℕ) in atTop, ∀ᵐ ω ∂P, |(n : ℝ) * f n ω| ≤ Y n ω)
    (hl : ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ Finset.range n, f i ω) / log n)
      atTop (𝓝 L)) :
    Tendsto (fun n => ∫ ω, |(∑ i ∈ Finset.range n, f i ω) / log n - L| ∂P)
      atTop (𝓝 0) := by
  have h := uniform (scaled hi hu hp he)
  exact vitali h.aestronglyMeasurable h.unifIntegrable
    (tendstoInMeasure_of_tendsto_ae h.aestronglyMeasurable hl)

end Harmonic

open Sequential Sequential.LogAverage
variable {l₀ u : ℝ} {a : ℕ → Ω → ℝ}

theorem adaptive_integrable (hiid : IsIIDSample q Xs P) (n : ℕ)
    {b : Ω → ℝ} (hm : Measurable[past hiid n] b) (hb : ∀ᵐ ω ∂P, |b ω| ≤ u) :
    Integrable (fun ω => B.predictiveLoss (b ω) Xs n ω) P := by
  obtain ⟨H,hH,hp,h⟩ := B.prediction_domination_uniform Xs
  have hq := (B.prediction_measurable hiid n hm).log
  have hd : Measurable[_, past hiid n] (id : Ω → Ω) :=
    measurable_id.mono le_rfl ((past hiid).le n)
  have hi : Integrable (fun ω => log (B.prediction (b ω) Xs n ω (Xs n ω))) P := by
    refine ((hiid.measurePreserving n).integrable_comp_of_integrable (hH.const_mul u)).mono'
      (hq.comp (hd.prodMk (hiid.measurePreserving n).measurable)).aestronglyMeasurable ?_
    filter_upwards [(hiid.measurePreserving n).quasiMeasurePreserving.ae h,
      B.ae_valid hiid, hb] with ω hx hv hw
    exact (hx _ _ (hv n) (b ω)).2.trans (mul_le_mul_of_nonneg_right hw (hp _))
  exact integrable_condExp.neg.congr
    (fresh_mean hiid n (f := fun ω x => log (B.prediction (b ω) Xs n ω x)) hq hi).neg

/-- Includes zero temperature parameter and arbitrary startup dates.
The crude direct forecast bound covers bounded effective sample sizes. -/
theorem bounded_envelope (hiid : IsIIDSample q Xs P) (hu : 0 < u) :
    ∃ Y : ℕ → Ω → ℝ, UniformIntegrable Y 1 P ∧ (∀ n ω, 0 ≤ Y n ω) ∧
      ∀ᵐ ω ∂P, ∀ n, ∀ t ∈ Icc 0 u, |n * B.predictiveLoss t Xs n ω| ≤ Y n ω := by
  obtain ⟨T,ht,Y,hY,hp,he⟩ := B.uniform_prediction hiid hu
  obtain ⟨H,hH,hp',h⟩ := B.prediction_domination_uniform Xs
  have ha := integral_nonneg («μ» := q) hp'
  let C := T * (∫ x, H x ∂q)
  have hc : 0 ≤ C := mul_nonneg ht.le ha
  refine ⟨fun n ω => Y n ω + C,
    Uniform.add hY (uniformIntegrable_const le_rfl (by simp) (memLp_const _)),
    fun n ω => add_nonneg (hp _ _) hc, ?_⟩
  filter_upwards [he, B.ae_valid hiid] with ω hw hv n t hb
  by_cases hh : T ≤ n * t
  · have hn : 0 < n := by
      by_contra! hn
      simp [Nat.eq_zero_of_le_zero hn, ht.not_ge] at hh
    have hpos := pos_of_mul_pos_right (ht.trans_le hh) (Nat.cast_nonneg _)
    exact le_add_of_le_of_nonneg (hw n hn _ ⟨hpos,hb.2⟩ hh).1 hc
  have hx := norm_integral_le_of_norm_le
    (f := fun x => log (B.prediction t Xs n ω x)) (hH.const_mul |t|)
    (h.mono fun x hh => (hh n ω (hv n) t).2)
  rw [Real.norm_eq_abs, integral_const_mul, abs_of_nonneg hb.1] at hx
  rw [predictiveLoss,abs_mul,abs_neg,abs_of_nonneg (Nat.cast_nonneg (α := ℝ) n)]
  refine le_add_of_nonneg_of_le (hp _ _) ((mul_le_mul_of_nonneg_left hx
    (Nat.cast_nonneg _)).trans ?_)
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_of_not_ge hh) ha

/-- A bounded predictable cooling schedule may be chosen from the data.
Convergence of power and effective sample size in probability suffices
for one-step convergence in mean absolute error. -/
theorem cooling_L1 (hiid : IsIIDSample q Xs P) (hu : 0 < u)
    (hm : ∀ n, Measurable[past hiid n] (a n))
    (hb : ∀ n, ∀ᵐ ω ∂P, a n ω ∈ Icc 0 u)
    (hz : Tendsto (uncurry a) (inProbability P) (𝓝 0))
    (hs : Tendsto (fun x : ℕ × Ω => x.1 * a x.1 x.2) (inProbability P) atTop) :
    Tendsto (fun n => ∫ ω, |n * B.predictiveLoss (a n ω) Xs n ω - B.lam| ∂P)
      atTop (𝓝 0) := by
  obtain ⟨Y,hY,hp,he⟩ := B.bounded_envelope hiid hu
  let F (n : ℕ) (ω) := n * B.predictiveLoss (a n ω) Xs n ω
  have hf (n) : AEStronglyMeasurable (F n) P :=
    ((B.adaptive_integrable hiid n (hm n) ((hb n).mono fun _ h =>
      (abs_of_nonneg h.1).le.trans h.2)).const_mul _).aestronglyMeasurable
  refine Harmonic.vitali hf (unifIntegrable_iff.mpr ?_)
    (tendsto_inProbability_iff.mp ((B.tempering hiid hz hs).predictive_limit hz))
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := unifIntegrable_iff.mp hY.unifIntegrable ε hε
  refine ⟨δ,hδ,fun n s h => (eLpNorm_mono_ae (hf n).restrict
    (ae_restrict_of_ae ?_)).trans (hd n s h)⟩
  filter_upwards [he,hb n] with ω hw ha
  simpa only [Real.norm_eq_abs, abs_of_nonneg (hp _ _)] using hw n _ ha

theorem predictive_budget (hiid : IsIIDSample q Xs P) (hβ : 0 < β) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, 1 < n →
      ∑ i ∈ Finset.range n, (∫ ω, |B.predictiveLoss β Xs i ω| ∂P) ≤ C * log n := by
  obtain ⟨Y,hY,hp,he⟩ := B.bounded_envelope hiid hβ
  exact Harmonic.budget (B.loss_integrable hiid _) hY hp
    (Eventually.of_forall fun n => he.mono fun _ hh => hh n _ ⟨hβ.le,le_rfl⟩)

/-- L¹ version of the almost-sure predictive law. In particular the sum
of actual Wat09 Bayes errors divided by log n recovers the local RLCT
in mean absolute deviation, including under misspecification. -/
theorem predictive_L1 (hiid : IsIIDSample q Xs P) (hl : 0 < l₀) (hu : 0 < u)
    (hm : ∀ n, Measurable[past hiid n] (a n))
    (hb : ∀ n, ∀ᵐ ω ∂P, a n ω ∈ Icc l₀ u)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => log (log n) * variation a n ω / log n)
      atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ω, |(∑ i ∈ Finset.range n, B.predictiveLoss (a i ω) Xs i ω) /
      log n - B.lam| ∂P) atTop (𝓝 0) := by
  obtain ⟨Y,hY,hp,he⟩ := B.bounded_envelope hiid hu
  refine Harmonic.mean (f := fun i ω => B.predictiveLoss (a i ω) Xs i ω)
    (fun n => B.adaptive_integrable hiid n (hm n) ((hb n).mono fun _ h =>
      (abs_of_nonneg (hl.le.trans h.1)).le.trans h.2)) hY hp ?_
      (B.predictive_switching hiid hl hu hm
        ((ae_all_iff.mpr hb).mono fun _ h => Eventually.of_forall h) ht)
  refine Eventually.of_forall fun n => ?_
  filter_upwards [he, hb n] with ω hw ha
  exact hw n _ ⟨hl.le.trans ha.1,ha.2⟩

end Sampling

end Rati.SLT.Phase.Basin
