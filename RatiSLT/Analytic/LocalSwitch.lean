/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Displacement

/-!
# Sampling law of finite temperature crossings

When the log prior odds stay fixed the effective sample size t = nβ
can stay finite at the switch. At that scale the score is determined
by the entire population Gibbs measure. The root is observable by
rational probes even when the empirical ordering is nonmonotone
elsewhere. All expectation and variance calculations use the original
observation law, with no independence across basins.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Real Set SingularLearningTheory
open Diagram

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} [IsProbabilityMeasure q]
  {Xs : ℕ → Ω → X} {x : ℕ × Ω} (B C : Basin q)

local notation "K" => excessLoss q B.p B.w₀
local notation "π₀" => priorMeasure B.φ B.W
local notation "f" => logDensityRatio B.p B.w₀

/-- The entire population Gibbs posterior at effective sample size t. -/
def equilibrium (t : ℝ) := Measure.expMeasure π₀ (fun w => t * K w)

/-- Centered log likelihood, averaged with the population Gibbs law. -/
def reading (t : ℝ) (x : X) := ∫ w, B.centeredLog x w ∂B.equilibrium t

theorem equilibrium_probability (t : ℝ) : IsProbabilityMeasure (B.equilibrium t) := by
  let : IsFiniteMeasure π₀ :=
    isFiniteMeasure_withDensity_ofReal B.prior_integrable.hasFiniteIntegral
  exact isProbabilityMeasure_expMeasure _
    (integral_prior_exp (B := B) B.standing.conditionI.continuousOn_K _)
    (integral_prior_pos (B := B) B.standing.conditionI.continuousOn_K t)

omit [IsProbabilityMeasure q] in
theorem equilibrium_mem (t : ℝ) : ∀ᵐ w ∂B.equilibrium t, w ∈ B.W :=
  ae_expMeasure_of_ae B.prior_mem

theorem equilibrium_integrable {g : (Fin B.d → ℝ) → ℝ} (t : ℝ) (hg : ContinuousOn g B.W) :
    Integrable g (B.equilibrium t) :=
  integrable_expMeasure _ (B.excess_measurable.const_mul _)
    (integral_prior_pos (B := B) B.standing.conditionI.continuousOn_K t)
    (B.integrable_prior (hg.mul (continuous_exp.comp_continuousOn
      (continuousOn_const.mul B.standing.conditionI.continuousOn_K).neg)))

theorem measurable_centeredLog : Measurable (Function.uncurry B.centeredLog) :=
  (B.excess_measurable.comp measurable_snd).sub
    (measurable_uncurry_logDensityRatio B.standing.measurable B.w₀)

theorem measurable_reading (t : ℝ) : Measurable (B.reading t) := by
  let := B.equilibrium_probability t
  exact B.measurable_centeredLog.stronglyMeasurable.integral_prod_right.measurable

/-- Fubini in L². The posterior is supported on W, where the relative
variance estimate is valid. No common pointwise envelope is assumed. -/
theorem joint_centeredLog {ν : Measure (Fin B.d → ℝ)} [IsProbabilityMeasure ν]
    (hw : ∀ᵐ w ∂ν, w ∈ B.W) :
    MemLp (Function.uncurry B.centeredLog) 2 (q.prod ν) := by
  obtain ⟨A, hA, ha⟩ := B.standing.rfv
  have hmeas := B.measurable_centeredLog.aestronglyMeasurable (μ := q.prod ν)
  have hm := (B.measurable_centeredLog.pow_const 2).aestronglyMeasurable (μ := q.prod ν)
  rw [memLp_two_iff_integrable_sq hmeas]
  refine (integrable_prod_iff' hm).mpr ⟨?_, ?_⟩
  · filter_upwards [hw] with w h
    exact ((memLp_const (K w)).sub (ha w h).1).integrable_sq
  obtain ⟨H, hH⟩ := B.standing.compact.exists_bound_of_continuousOn
    B.standing.conditionI.continuousOn_K
  have hm' := (B.measurable_centeredLog.pow_const 2).stronglyMeasurable
  refine (integrable_const (H/A)).mono' hm'.norm.integral_prod_left'.aestronglyMeasurable ?_
  filter_upwards [hw] with w h
  have hv := (ha w h).1
  have hsq : Integrable (fun x => f x w ^ 2) q := hv.integrable_sq
  have h₂ : ∫ z, f z w ^ 2 ∂q ≤ H/A := by
    rw [le_div_iff₀ hA, mul_comm]
    exact (ha w h).2.trans ((le_abs_self _).trans (hH w h))
  change ‖∫ z, ‖B.centeredLog z w ^ 2‖ ∂q‖ ≤ H/A
  simp only [norm_eq_abs, abs_of_nonneg (sq_nonneg (_:ℝ))]
  rw [abs_of_nonneg (integral_nonneg fun _ => sq_nonneg _)]
  have hi := hv.integrable (by norm_num)
  have he : ∫ z, B.centeredLog z w ^ 2 ∂q = (∫ z, f z w ^ 2 ∂q) - (K w)^2 := by
    simp only [centeredLog, sub_sq]
    have hi' : Integrable (fun z => K w ^ 2 - 2 * K w * f z w) q :=
      (integrable_const _).sub (hi.const_mul _)
    rw [integral_add hi' hsq,
      integral_sub (integrable_const _) (hi.const_mul _), integral_const, integral_const_mul,
      probReal_univ, one_smul]
    unfold excessLoss
    ring
  rw [he]
  exact (sub_le_self _ (sq_nonneg _)).trans h₂

theorem mean_reading (t : ℝ) : ∫ z, B.reading t z ∂q = 0 := by
  let := B.equilibrium_probability t
  have hw := B.equilibrium_mem t
  have he := (B.joint_centeredLog hw).integrable (by norm_num)
  unfold reading
  rw [integral_integral_swap he]
  obtain ⟨_, _, ha⟩ := B.standing.rfv
  refine integral_eq_zero_of_ae ?_
  filter_upwards [hw] with w h
  rw [show (fun z => B.centeredLog z w) = fun z => K w - f z w from rfl,
    integral_sub (integrable_const _) ((ha w h).1.integrable (by norm_num)),
    integral_const, probReal_univ, one_smul, excessLoss, sub_self, Pi.zero_apply]

theorem reading_memLp (t : ℝ) : MemLp (B.reading t) 2 q := by
  let := B.equilibrium_probability t
  have hj := (B.joint_centeredLog (B.equilibrium_mem t)).integrable_sq
  have hm := (B.measurable_reading t).aestronglyMeasurable (μ := q)
  rw [memLp_two_iff_integrable_sq hm]
  refine hj.integral_prod_left.mono' ((B.measurable_reading t).pow_const 2).aestronglyMeasurable ?_
  filter_upwards [hj.prod_right_ae] with z hz
  have hv : MemLp (B.centeredLog z) 2 (B.equilibrium t) :=
    (memLp_two_iff_integrable_sq
      (B.measurable_centeredLog.of_uncurry_left (x := z)).aestronglyMeasurable).mpr hz
  have he := variance_nonneg _ _ |>.trans_eq (variance_eq_sub hv)
  rw [norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
  exact sub_nonneg.mp he

theorem reading_score (t : ℝ) (z : X) :
    √t * B.reading t z / 2 = B.populationScore t z := by
  rw [reading, equilibrium, integral_expMeasure_eq_ratio _ (B.excess_measurable.const_mul _),
    ← B.population_eq, B.prior_integral, populationScore]
  ring

/-- Sum of the centered readings on the scale of the central limit theorem. -/
def readingSum (Xs : ℕ → Ω → X) (t : ℝ) (x : ℕ × Ω) :=
  (√x.1)⁻¹ * ∑ i ∈ Finset.range x.1, B.reading t (Xs i x.2)

local notation "Kn" => empiricalExcessLoss B.p B.w₀ Xs (Prod.fst x) (Prod.snd x)

variable {B C}

private theorem sample_reading (t : ℝ) (hn : 0 < x.1)
    (hc : ∀ i ∈ Finset.range x.1, ContinuousOn (f (Xs i x.2)) B.W) :
    (∫ w, K w - Kn w ∂B.equilibrium t) = B.readingSum Xs t x / √x.1 := by
  have h₁ : (x.1 : ℝ) ≠ 0 := by positivity
  have hm : (fun w => K w - Kn w) = fun w =>
      (∑ i ∈ Finset.range x.1, B.centeredLog (Xs i x.2) w) / x.1 := by
    ext w
    simp only [centeredLog, empiricalExcessLoss, Finset.sum_sub_distrib, Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, sub_div, mul_div_cancel_left₀ _ h₁]
  have he := integral_finsetSum (Finset.range x.1)
    (fun i hi => B.equilibrium_integrable t
      (B.standing.conditionI.continuousOn_K.sub (hc i hi)))
  rw [hm, integral_div]
  change (∫ w, ∑ i ∈ Finset.range x.1,
    (K - f (Xs i x.2)) w ∂B.equilibrium t) / x.1 = _
  rw [he, readingSum, ← div_eq_inv_mul, ← div_mul_eq_div_div, mul_self_sqrt (Nat.cast_nonneg _)]
  rfl

private theorem first_order (hv : B.Valid Xs x) (t : ℝ) :
    (∫ w, (1 + t * (K w - Kn w)) * exp (-(t * K w)) ∂π₀) =
      B.population t + t * (∫ w, K w - Kn w ∂B.equilibrium t) * B.population t := by
  have hk := B.standing.conditionI.continuousOn_K
  have h₁ := integral_prior_exp (B := B) hk t
  have h₂ : Integrable (fun w => t * (K w - Kn w) * exp (-(t * K w))) π₀ :=
    B.integrable_prior ((continuousOn_const.mul (hk.sub hv.cont)).mul
      (continuous_exp.comp_continuousOn (continuousOn_const.mul hk).neg))
  simp_rw [add_mul, one_mul]
  rw [integral_add h₁ h₂, equilibrium,
    integral_expMeasure_eq_ratio _ (B.excess_measurable.const_mul _), ← B.population_eq,
    mul_assoc, div_mul_cancel₀ _ (B.population_pos t).ne']
  simp only [mul_assoc, integral_const_mul]

private theorem residual_bound {t D : ℝ} (hv : B.Valid Xs x) (hd : B.Deviation Xs x D)
    (hn : 0 < x.1) (ht : 0 < t) (hu : t ≤ (x.1 : ℝ)) (hp : 0 ≤ D) :
    |B.relative (t/x.1) Xs x -
      (B.population t + t * (∫ w, K w - Kn w ∂B.equilibrium t) * B.population t)| ≤
      64 * D * exp D * (t/x.1) * B.population (t/2) := by
  have hn' : 0 < (x.1 : ℝ) := by positivity
  have hk := B.standing.conditionI.continuousOn_K
  have hj : Integrable (fun w => (1+t*(K w-Kn w))*exp (-(t*K w))) π₀ :=
    B.integrable_prior ((continuousOn_const.add (continuousOn_const.mul (hk.sub hv.cont))).mul
      (continuous_exp.comp_continuousOn (continuousOn_const.mul hk).neg))
  have hZ : B.relative (t/x.1) Xs x = ∫ w, exp (-(t * Kn w)) ∂π₀ := by
    rw [relative, normalizedEvidence, B.prior_integral, mul_div_cancel₀ _ hn'.ne']
  rw [hZ, ← first_order hv, ← integral_sub (integral_prior_exp (B := B) hv.cont t) hj,
    B.population_eq (t/2), ← integral_const_mul, ← norm_eq_abs]
  refine norm_integral_le_of_norm_le ((integral_prior_exp (B := B) hk _).const_mul _) ?_
  rw [priorMeasure, ae_withDensity_iff' B.prior_integrable.aemeasurable.ennreal_ofReal]
  filter_upwards [hd, ae_restrict_mem B.standing.compact.measurableSet] with w hw hh hφ
  have h₁ := hw (by intro he; simp [he] at hφ)
  have he : (t * (K w-Kn w))^2 ≤ t/x.1 * (D * (t * K w)) := by
    rw [mul_pow, sub_sq_comm, div_mul_eq_mul_div, le_div_iff₀ hn']
    linear_combination t ^ 2 * h₁
  have h₂ := Perturbation.taylor (mul_nonneg ht.le (B.standing.rfv.excessLoss_nonneg w hh)) hp
    (div_pos ht hn').le ((div_le_one hn').mpr hu) he (by norm_num : |(1:ℝ)| ≤ 1)
    (by norm_num : |(0:ℝ)| ≤ 1) (by norm_num : |(0:ℝ)| ≤ 1)
  simpa only [zero_mul, add_zero, sub_zero, one_mul, show -(t * K w) + t * (K w-Kn w) =
    -(t * Kn w) by ring, div_mul_eq_mul_div, norm_eq_abs] using h₂

private theorem scaled_bound {t D : ℝ} (hv : B.Valid Xs x) (hd : B.Deviation Xs x D)
    (hn : 0 < x.1) (ht : 0 < t) (hu : t ≤ (x.1 : ℝ)) (hp : 0 ≤ D)
    (hc : ∀ i ∈ Finset.range x.1, ContinuousOn (f (Xs i x.2)) B.W) :
    |(B.relative (t/x.1) Xs x - B.population t) / (t / √x.1) -
      B.population t * B.readingSum Xs t x| ≤
        64 * D * exp D * B.population (t/2) / √x.1 := by
  have h := residual_bound hv hd hn ht hu hp
  rw [sample_reading t hn hc] at h
  have hs : 0 < √(x.1 : ℝ) := by positivity
  rw [div_sub' (div_pos ht hs).ne',abs_div,abs_of_pos (div_pos ht hs),div_le_iff₀ (div_pos ht hs),
    sub_sub, show t / √x.1 * (B.population t * B.readingSum Xs t x) =
      t * (B.readingSum Xs t x / √x.1) * B.population t by ring]
  refine h.trans_eq ?_
  rw [div_mul_div_comm, mul_self_sqrt (Nat.cast_nonneg _)]
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] (B C)

theorem reading_clt (hiid : IsIIDSample q Xs P) (t : ℝ) :
    TendstoInDistribution (fun n ω => B.readingSum Xs t (n, ω)) atTop id (fun _ => P)
      (gaussianReal 0 Var[B.reading t; q].toNNReal) := by
  simpa only [readingSum, B.mean_reading, mul_zero, sub_zero] using
    centered_clt (B.measurable_reading t) (B.reading_memLp t) hiid

theorem tight_real {Y : ℕ × Ω → ℝ} {Ω' : Type*} [MeasurableSpace Ω']
    {Q : Measure Ω'} [IsProbabilityMeasure Q] {Z : Ω' → ℝ}
    (h : TendstoInDistribution (fun n ω => Y (n, ω)) atTop Z (fun _ => P) Q) :
    Tight P Y := by
  intro ε hε
  obtain ⟨M, N, hM⟩ := h.eventually_measure_norm_gt_le hε
  refine ⟨M, ?_⟩
  filter_upwards [eventually_ge_atTop N] with n hn
  exact ENNReal.toReal_le_of_le_ofReal hε.le (by simpa only [norm_eq_abs] using hM n hn)

/-- Linear response of the empirical partition function around the
exact population Laplace transform at a fixed positive argument. -/
theorem partition_response (hiid : IsIIDSample q Xs P) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x => (B.relative (t/x.1) Xs x - B.population t) / (t / √x.1) -
      B.population t * B.readingSum Xs t x) (inProbability P) (𝓝 0) := by
  obtain ⟨D, hD, hp, hd⟩ := B.deviation_tight hiid
  refine Metric.tendsto_nhds.mpr fun ε he => eventually_inProbability.mpr fun δ hδ => ?_
  obtain ⟨M, hM⟩ := hD _ (half_pos hδ)
  let H := |M|
  have hlim := (tendsto_const_nhds (x := 64 * H * exp H * B.population (t/2))).div_atTop
    (Contest.root_scale (P := P))
  have hi : ∀ᶠ x in inProbability P, B.Valid Xs x ∧ B.Deviation Xs x (D x) ∧
      ∀ i ∈ Finset.range x.1, ContinuousOn (f (Xs i x.2)) B.W := by
    refine eventually_of_ae ((eventually_gt_atTop 0).mono fun n hn => ?_)
    filter_upwards [B.ae_valid hiid, hd, ae_all_iff.mpr fun i =>
      (hiid.measurePreserving i).quasiMeasurePreserving.ae B.standing.continuousOn] with ω hv hw hc
    exact ⟨hv n, hw n hn, fun i _ => hc i⟩
  have hu := (hi.and (hlim.eventually (gt_mem_nhds he))).and
    ((tendsto_natCast_atTop_atTop.comp horizon).eventually_ge_atTop t)
  filter_upwards [hM, eventually_inProbability.mp hu _ (half_pos hδ)] with n hn hv
  refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
    ((add_le_add hn hv).trans_eq (add_halves δ)))
  intro ω hw
  refine or_iff_not_imp_left.mpr fun hh h => hw ?_
  rw [Real.dist_eq, sub_zero]
  have hn' : 0 < n := by exact_mod_cast ht.trans_le (show t ≤ (n:ℝ) from h.2)
  have h₁ := scaled_bound h.1.1.1 h.1.1.2.1 hn' ht h.2 (hp _) h.1.1.2.2
  apply lt_of_le_of_lt h₁
  refine lt_of_le_of_lt ?_ h.1.2
  have hh' : D (n, ω) ≤ H := (le_abs_self _).trans ((le_of_not_gt hh).trans (le_abs_self _))
  have := hp (n, ω)
  have := B.population_pos (t/2)
  gcongr

/-- Pointwise linear response at any fixed effective size. -/
theorem local_response (hiid : IsIIDSample q Xs P) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x => (B.fitted Xs x t - B.sampleEnergy Xs x t) / (t / √x.1) -
      B.readingSum Xs t x) (inProbability P) (𝓝 0) := by
  have h₁ := B.partition_response hiid ht
  have h₂ := tight_real (Y := B.readingSum Xs t) (B.reading_clt hiid t)
  have hp := B.population_pos t
  have h₃ := (Tight.bounded (U := fun _ => B.population t) («K» := |B.population t|)
    (P := P) (Eventually.of_forall fun _ => le_rfl)).mul h₂
  have hv : Tight P (fun x =>
      (B.relative (t/x.1) Xs x - B.population t) / (t / √x.1)) := by
    refine ((Tight.of_tendsto_zero h₁).add h₃).congr ?_
    exact Eventually.of_forall fun _ => sub_add_cancel _ _
  have hn : ∀ᶠ x in inProbability P, 0 < t / √x.1 :=
    (Contest.root_scale.eventually_gt_atTop 0).mono fun _ hx => div_pos ht hx
  have hz : Tendsto (fun x => B.relative (t/x.1) Xs x) (inProbability P)
      (𝓝 (B.population t)) := by
    have h₄ := (hv.mul_vanishing
      (tendsto_const_nhds (x := t) |>.div_atTop Contest.root_scale)).add_const (B.population t)
    rw [zero_add] at h₄
    refine h₄.congr' ?_
    filter_upwards [hn] with x hx
    rw [div_mul_cancel₀ _ hx.ne', sub_add_cancel]
  have hl := log_delta hp hz tendsto_const_nhds hn h₂ h₁
  have hvalid : ∀ᶠ x in inProbability P, B.Valid Xs x :=
    eventually_of_ae (Eventually.of_forall fun n => (B.ae_valid hiid).mono fun _ hv => hv n)
  refine hl.congr' ?_
  filter_upwards [hvalid, horizon.eventually_gt_atTop 0] with x hv hn
  rw [← neg_sub (B.sampleEnergy Xs x t), hv.sample_error hn, neg_sub]

/-- Contrast of the two Gibbs averages of the log likelihood, up to
an additive constant that leaves its variance unchanged. -/
def equilibriumContrast (t : ℝ) :=
  B.contrast C + (B.reading t - C.reading t)

def equilibriumNoise (Xs : ℕ → Ω → X) (t : ℝ) (x : ℕ × Ω) :=
  B.fitNoise C Xs x + (B.readingSum Xs t x - C.readingSum Xs t x)

variable {B C}

theorem measurable_equilibriumContrast (B C : Basin q) (t : ℝ) :
    Measurable (B.equilibriumContrast C t) :=
  (B.measurable_reference.sub C.measurable_reference).add
    ((B.measurable_reading t).sub (C.measurable_reading t))

theorem equilibriumContrast_memLp (h₂ : MemLp (B.contrast C) 2 q) (t : ℝ) :
    MemLp (B.equilibriumContrast C t) 2 q :=
  h₂.add ((B.reading_memLp t).sub (C.reading_memLp t))

theorem equilibrium_mean (hl : Integrable B.reference q) (hr : Integrable C.reference q)
    (t : ℝ) : ∫ z, B.equilibriumContrast C t z ∂q = C.loss - B.loss := by
  have hb := (B.reading_memLp t).integrable (by norm_num)
  have hc := (C.reading_memLp t).integrable (by norm_num)
  rw [equilibriumContrast, integral_add' (show Integrable (B.contrast C) q from hl.sub hr)
    (hb.sub hc), integral_sub' hb hc, B.mean_reading, C.mean_reading, sub_zero, add_zero,
    B.contrast_mean C hl hr]

omit [MeasurableSpace Ω] in
theorem equilibrium_statistic (hl : Integrable B.reference q) (hr : Integrable C.reference q)
    (t : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    B.equilibriumNoise C Xs t (n, ω) = Response.statistic q Xs (B.equilibriumContrast C t) n ω := by
  rw [equilibriumNoise, B.fitNoise_sum, Response.statistic, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul, equilibrium_mean hl hr]
  simp only [equilibriumContrast, readingSum, Pi.add_apply, Pi.sub_apply, Finset.sum_add_distrib,
    Finset.sum_sub_distrib]
  ring

theorem equilibrium_clt (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q) (t : ℝ) :
    TendstoInDistribution (fun n ω => B.equilibriumNoise C Xs t (n, ω)) atTop id (fun _ => P)
      (gaussianReal 0 Var[B.equilibriumContrast C t; q].toNNReal) := by
  simp only [equilibrium_statistic hl hr, Response.statistic, Finset.sum_sub_distrib,
    Finset.sum_const, Finset.card_range, nsmul_eq_mul]
  exact centered_clt (B.measurable_equilibriumContrast C t) (equilibriumContrast_memLp h₂ t) hiid

theorem fixed_noise (hiid : IsIIDSample q Xs P) (B C : Basin q) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun x => (B.diagram C t - B.sampleDiagram C Xs x t) / (t / √x.1) -
      B.equilibriumNoise C Xs t x) (inProbability P) (𝓝 0) := by
  have he := (B.local_response hiid ht).sub (C.local_response hiid ht)
  rw [sub_zero] at he
  refine he.congr fun x => ?_
  simp only [diagram, sampleDiagram, Pi.sub_apply, equilibriumNoise, fitNoise, fitted]
  rw [div_div_eq_mul_div, div_div_eq_mul_div, div_div_eq_mul_div]
  field_simp
  ring

/-! ## Root laws -/

/-- Signed local displacement in units of sampling noise. The
orientation is determined by the derivative of the population curve. -/
def localMove (B C : Basin q) (Xs : ℕ → Ω → X) (t δ : ℝ) (x : ℕ × Ω) :=
  deriv (B.diagram C) t *
    ((locate (B.diagram C) (B.sampleDiagram C Xs x) (B.diagram C t) δ t - t) / (t / √x.1))

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_localMove (B C : Basin q) (hiid : IsIIDSample q Xs P) (t δ : ℝ) (n : ℕ) :
    AEMeasurable (fun ω => B.localMove C Xs t δ (n, ω)) P :=
  (((measurable_locate (F := B.diagram C) (r := B.diagram C t) (δ := δ) (t := t)
    («f» := fun ω => B.sampleDiagram C Xs (n, ω))
    (B.measurable_sampleDiagram C hiid n)).sub_const t).div_const (t / √n)).const_mul _

/-- First-order representation with the actual common observations.
We need neither an ordering of population losses nor a gap between
the RLCTs. -/
theorem local_limit (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q)
    {t : ℝ} (ht : 0 < t) (hd : deriv (B.diagram C) t ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ), Tendsto (fun x =>
      B.localMove C Xs t δ x - B.equilibriumNoise C Xs t x) (inProbability P) (𝓝 0) := by
  have h := diagram_limit hiid hl hr
  have hy := tight_real (Y := B.equilibriumNoise C Xs t) (equilibrium_clt hiid hl hr h₂ t)
  filter_upwards [h.branches hd, self_mem_nhdsWithin] with δ hb (hδ : 0 < δ)
  obtain ⟨a, ha, he⟩ := h.displacement hδ hd hb
  unfold localMove
  refine pullback_noise hd ha hy ((fixed_noise hiid B C ht).congr' ?_)
  filter_upwards [he, ha.eventually_ne hd] with x hx hu
  rw [hx, ← mul_div_assoc, mul_div_cancel₀ _ hu]

/-- CLT for the selected empirical crossing at fixed log prior odds
equal to the population gap at t. -/
theorem fixed_crossing_clt (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (h₂ : MemLp (B.contrast C) 2 q)
    {t : ℝ} (ht : 0 < t) (hd : deriv (B.diagram C) t ≠ 0) :
    ∀ᶠ δ in 𝓝[>] (0:ℝ),
      TendstoInDistribution (fun n ω => B.localMove C Xs t δ (n, ω)) atTop id (fun _ => P)
        (gaussianReal 0 Var[B.equilibriumContrast C t; q].toNNReal) := by
  filter_upwards [local_limit hiid hl hr h₂ ht hd] with δ hδ
  exact tendstoInDistribution_of_tendstoInMeasure_sub _ _ (equilibrium_clt hiid hl hr h₂ t)
    (tendsto_inProbability_iff.mp hδ) (B.measurable_localMove C hiid t δ)

/-- Joint switch law for an arbitrary finite collection of transverse
crossings on the same sample. Pairs and locations can repeat. A single
Gaussian law works for every sufficiently small search radius. -/
theorem local_joint {I : Type*} [Finite I] (hiid : IsIIDSample q Xs P)
    {D E : I → Basin q} {T : I → ℝ}
    (hl : ∀ i, Integrable (D i).reference q) (hr : ∀ i, Integrable (E i).reference q)
    (h₂ : ∀ i, MemLp ((D i).contrast (E i)) 2 q) (ht : ∀ i, 0 < T i)
    (hd : ∀ i, deriv ((D i).diagram (E i)) (T i) ≠ 0) :
    ∃ (μ : Measure (I → ℝ)) (_ : IsProbabilityMeasure μ), IsGaussian μ ∧
      (∀ i, ∫ z, z i ∂μ = 0) ∧
      (∀ i j, cov[fun z => z i, fun z => z j; μ] =
        cov[(D i).equilibriumContrast (E i) (T i), (D j).equilibriumContrast (E j) (T j); q]) ∧
      ∀ᶠ δ in 𝓝[>] (0:ℝ), TendstoInDistribution
        (fun n ω i => (D i).localMove (E i) Xs (T i) δ (n, ω)) atTop id (fun _ => P) μ := by
  let := Fintype.ofFinite I
  let g i := (D i).equilibriumContrast (E i) (T i)
  obtain ⟨μ, hp, hg, h0, hc, hy⟩ := Response.vector (g := g) hiid
    (fun i => (D i).measurable_equilibriumContrast (E i) (T i))
    (fun i => equilibriumContrast_memLp (h₂ i) (T i))
  refine ⟨μ, hp, hg, h0, hc, ?_⟩
  filter_upwards [eventually_all.mpr fun i =>
    local_limit hiid (hl i) (hr i) (h₂ i) (ht i) (hd i)] with δ hδ
  refine tendstoInDistribution_of_tendstoInMeasure_sub _ _ hy ?_
    (fun n => AEMeasurable.of_eval fun i => (D i).measurable_localMove (E i) hiid (T i) δ n)
  let err (x : ℕ × Ω) (i : I) :=
    (D i).localMove (E i) Xs (T i) δ x - Response.statistic q Xs (g i) x.1 x.2
  refine (tendsto_inProbability_iff («f» := err) (a := 0)).mp (tendsto_pi_nhds.mpr fun i => ?_)
  exact (hδ i).congr fun x => congrArg (_ - ·) (equilibrium_statistic (hl i) (hr i) _ Xs x.1 x.2)

end Rati.SLT.Phase.Basin
