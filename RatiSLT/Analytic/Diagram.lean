/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Crossing
import RatiSLT.Analytic.PopulationScore
import RatiSLT.Phase.Diagram
import RatiSLT.Phase.PooledMarket

/-!
# Fixed models, fixed priors and the full temperature axis

Let t = nβ. The population curve for one basin is tL minus the log
Laplace transform of its prior under the excess loss. Its empirical
counterpart is exactly the sample free energy at power t/n. The
resolved relative deviation bound gives a simultaneous comparison
at every real t. Concavity then transfers derivatives even at infinity.

For any two fixed models of unequal optimal loss there are finitely
many exceptional prior odds. For any other fixed odds, with probability
tending to one, the entire empirical diagram on β ≥ 0 is an ordered
perturbation of the deterministic diagram in t. Both likelihoods
may be misspecified. Only integrability of reference log likelihoods
is needed beyond the local Watanabe hypotheses.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open Filter Topology MeasureTheory ProbabilityTheory Real Set SingularLearningTheory
open Diagram

variable {X Ω : Type*} [MeasurableSpace X] {q : Measure X} (B C : Basin q)
  {Xs : ℕ → Ω → X} {x : ℕ × Ω}

local notation "μ" => priorMeasure B.φ B.W
local notation "K" => excessLoss q B.p B.w₀
local notation "Kn" => empiricalExcessLoss B.p B.w₀ Xs (Prod.fst x) (Prod.snd x)

/-- A linear reference term and a cumulant generating function. -/
def curve (k : (Fin B.d → ℝ) → ℝ) (L t : ℝ) :=
  t * L - log (∫ w, exp (-(t * k w)) ∂μ)

/-- Fixed population energy at effective sample size t. -/
def profileEnergy := B.curve K B.loss

/-- Actual empirical energy reparametrized by effective sample size. -/
def sampleEnergy (Xs : ℕ → Ω → X) (x : ℕ × Ω) (t : ℝ) :=
  B.energy (t / x.1) Xs x

/-- Log odds for C over B before an extra prior weight is put on B. -/
def diagram := B.profileEnergy - C.profileEnergy

def sampleDiagram (Xs : ℕ → Ω → X) (x : ℕ × Ω) :=
  B.sampleEnergy Xs x - C.sampleEnergy Xs x

theorem profileEnergy_eq (t : ℝ) :
    B.profileEnergy t = t * B.loss - log (B.population t) := by
  simp only [profileEnergy, curve, B.prior_integral, population,
    SingularLearningTheory.laplaceIntegral, mul_one]

variable {B C}

theorem Valid.sampleEnergy_eq (h : B.Valid Xs x) (hn : 0 < x.1) :
    B.sampleEnergy Xs x = B.curve Kn (B.fit Xs x) := by
  have hp : 0 < (x.1:ℝ) := by positivity
  ext t
  rw [sampleEnergy, h.energy_identity, curve, B.prior_integral, relative, normalizedEvidence,
    mul_div_cancel₀ _ hp.ne', ← mul_assoc, div_mul_cancel₀ _ hp.ne']

variable {k k' : (Fin B.d → ℝ) → ℝ} {L L' D : ℝ}

theorem integral_prior_exp (hk : ContinuousOn k B.W) (t : ℝ) :
    Integrable (fun w => exp (-(t * k w))) μ :=
  B.integrable_prior (continuous_exp.comp_continuousOn (continuousOn_const.mul hk).neg)

theorem integral_prior_pos (hk : ContinuousOn k B.W) (t : ℝ) :
    0 < ∫ w, exp (-(t * k w)) ∂μ := by
  have he := integral_prior_exp (B := B) hk t
  simp_rw [← mul_neg] at he ⊢
  exact mgf_pos' (X := fun w => -k w) B.prior_nonzero he

theorem curve_regular (hk : ContinuousOn k B.W) (L : ℝ) :
    AnalyticOnNhd ℝ (B.curve k L) univ ∧ ConcaveOn ℝ univ (B.curve k L) := by
  let Z := fun w => -k w
  have hi (t : ℝ) : t ∈ interior (integrableExpSet Z μ) := by
    refine mem_interior_iff_mem_nhds.mpr (Eventually.of_forall fun s => ?_)
    change Integrable (fun w => exp (s * -k w)) μ
    simp only [mul_neg]
    exact integral_prior_exp (B := B) hk s
  have he : B.curve k L = (fun t => t*L) - cgf Z μ := by
    ext t
    simp only [curve, Pi.sub_apply, cgf, mgf, Z, mul_neg]
  have ha := fun t => analyticAt_cgf (hi t)
  have hc : ConcaveOn ℝ univ (fun t => t*L) := by
    refine ⟨convex_univ, fun x _ y _ a b _ _ _ => ?_⟩
    simp only [smul_eq_mul]
    exact le_of_eq (by ring)
  rw [he]
  refine ⟨fun t _ => (analyticAt_id.mul analyticAt_const).sub (ha t), hc.sub ?_⟩
  apply convexOn_univ_of_deriv2_nonneg (fun t => (ha t).differentiableAt)
    (fun t => (ha t).deriv.differentiableAt)
  intro t
  have hd := iteratedDeriv_two_cgf_eq_integral (hi t)
  rw [iteratedDeriv_succ, iteratedDeriv_one] at hd
  rw [Function.iterate_succ_apply', Function.iterate_one, hd]
  exact div_nonneg (integral_nonneg fun _ => by positivity) mgf_nonneg

private theorem log_integral_le (hk : ContinuousOn k B.W) (hk' : ContinuousOn k' B.W)
    (h : ∀ᵐ w ∂μ, |k w - k' w| ≤ D) (t : ℝ) :
    log (∫ w, exp (-(t * k w)) ∂μ) ≤ |t| * D + log (∫ w, exp (-(t * k' w)) ∂μ) := by
  rw [log_le_iff_le_exp (integral_prior_pos (B := B) hk t), exp_add,
    exp_log (integral_prior_pos (B := B) hk' t), ← integral_const_mul]
  refine integral_mono_ae (integral_prior_exp (B := B) hk t)
    ((integral_prior_exp (B := B) hk' t).const_mul _) ?_
  filter_upwards [h] with w hw
  rw [← exp_add, exp_le_exp]
  have h₁ := mul_le_mul_of_nonneg_left hw (abs_nonneg t)
  rw [← abs_mul] at h₁
  linarith [(abs_le.mp h₁).1]

/-- A comparison that holds uniformly in the temperature and is
insensitive to the normalization of the prior. -/
theorem curve_error (hk : ContinuousOn k B.W) (hk' : ContinuousOn k' B.W)
    (h : ∀ᵐ w ∂μ, |k w - k' w| ≤ D) (t : ℝ) :
    |B.curve k L t - B.curve k' L' t| ≤ |t| * (|L-L'| + D) := by
  have hl := log_integral_le hk hk' h t
  have hu := log_integral_le (B := B) (D := D) hk' hk
    (h.mono fun _ h' => by rw [abs_sub_comm]; exact h') t
  rw [curve, curve, abs_le, mul_add, ← abs_mul]
  constructor <;> linarith [le_abs_self (t * (L-L')), neg_le_abs (t * (L-L'))]

variable [IsProbabilityMeasure q] (B)

/-- The limiting slope is the local loss even for a singular model. -/
theorem profile_rate : Tendsto (fun t => B.profileEnergy t / t) atTop (𝓝 B.loss) := by
  have hl := Profile.log_div
  have hh := (Profile.log_div.comp tendsto_log_atTop).mul hl
  have hp := (hl.const_mul (-B.lam)).add (hh.const_mul ((B.m : ℝ) - 1))
  have ht := tendsto_const_nhds (x := B.loss) |>.sub
    (((B.amplitude_limit.log B.amplitude_pos.ne').div_atTop tendsto_id).add hp)
  simp only [mul_zero, add_zero, sub_zero] at ht
  refine ht.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ),
    B.amplitude_limit.eventually (lt_mem_nhds B.amplitude_pos)] with t h₁ h₂
  have hs := one_pos.trans h₁
  have ha := (div_pos_iff_of_pos_right (laplaceScale_pos h₁)).mp h₂
  rw [B.profileEnergy_eq, log_div ha.ne' (laplaceScale_pos h₁).ne', sub_div, sub_div,
    mul_div_cancel_left₀ _ hs.ne']
  simp only [id_eq, Function.comp_def, laplaceScale,
    log_mul (rpow_pos_of_pos hs _).ne' (rpow_pos_of_pos (log_pos h₁) _).ne',
    log_rpow hs, log_rpow (log_pos h₁), div_mul_div_cancel₀ (log_pos h₁).ne']
  ring

variable {B} {l : Filter (ℕ × Ω)} {b : ℕ × Ω → ℝ}

omit [IsProbabilityMeasure q] in
theorem Deviation.uniform (h : B.Deviation Xs x D) (hn : 0 < x.1) (hp : 0 ≤ D)
    {H : ℝ} (hH : ∀ w ∈ B.W, K w ≤ H) :
    ∀ᵐ w ∂μ, |Kn w - K w| ≤ √(D / x.1 * H) := by
  rw [priorMeasure, ae_withDensity_iff' B.prior_integrable.aemeasurable.ennreal_ofReal]
  filter_upwards [h, ae_restrict_mem B.standing.compact.measurableSet] with w hw hv he
  have ht := (hw (by intro hf; simp [hf] at he)).trans (mul_le_mul_of_nonneg_left (hH w hv) hp)
  apply le_sqrt_of_sq_le
  rw [sq_abs, div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm]
  exact ht

namespace Tempering

variable (h : B.Tempering Xs l b)
include h

theorem uniform_loss :
    ∃ a : ℕ × Ω → ℝ, Tendsto a l (𝓝 0) ∧ ∀ᶠ x in l,
      ∀ᵐ w ∂μ, |empiricalExcessLoss B.p B.w₀ Xs x.1 x.2 w - K w| ≤ a x := by
  obtain ⟨D, hD, hd⟩ := h.small
  have ht : Tendsto (fun x => D x / x.1) l (𝓝 0) := by
    refine (hd.div_atTop h.scale).congr' ?_
    filter_upwards [h.pos] with x hp
    exact mul_div_mul_right _ _ hp.ne'
  obtain ⟨H, hH⟩ := B.standing.compact.exists_bound_of_continuousOn
    B.standing.conditionI.continuousOn_K
  have he := (ht.mul_const H).sqrt
  rw [zero_mul, sqrt_zero] at he
  refine ⟨_, he, ?_⟩
  filter_upwards [hD, h.scale.eventually_gt_atTop 0, h.pos] with x hx hs hp
  have hn : 0 < x.1 := by exact_mod_cast pos_of_mul_pos_left hs hp.le
  refine hx.2.uniform hn hx.1 fun w hw => ?_
  rw [← Real.norm_of_nonneg (B.standing.rfv.excessLoss_nonneg w hw)]
  exact hH w hw

/-- A simultaneous small error in the energy divided by the
effective sample size. This estimate works right up to zero. -/
theorem uniform_curve (hf : Tendsto (B.fit Xs) l (𝓝 B.loss)) :
    ∃ a : ℕ × Ω → ℝ, Tendsto a l (𝓝 0) ∧ ∀ᶠ x in l, ∀ t,
      |B.sampleEnergy Xs x t - B.profileEnergy t| ≤ |t| * a x := by
  obtain ⟨a, ha, h'⟩ := h.uniform_loss
  have ht := (hf.sub_const B.loss).abs.add ha
  rw [sub_self, abs_zero, zero_add] at ht
  refine ⟨_, ht, ?_⟩
  filter_upwards [h', h.valid, h.scale.eventually_gt_atTop 0, h.pos] with x hx hv hs hp t
  have hn : 0 < x.1 := by exact_mod_cast pos_of_mul_pos_left hs hp.le
  rw [hv.sampleEnergy_eq hn, profileEnergy]
  exact curve_error hv.cont B.standing.conditionI.continuousOn_K hx t

/-- A single auxiliary vanishing-temperature schedule certifies
profile convergence for the entire axis. -/
theorem profile_limit (hf : Tendsto (B.fit Xs) l (𝓝 B.loss)) :
    ProfileLimit l B.profileEnergy (B.sampleEnergy Xs) B.loss := by
  obtain ⟨ha, hc⟩ := curve_regular (B := B) B.standing.conditionI.continuousOn_K B.loss
  have he : ∀ᶠ x in l, B.Valid Xs x ∧ 0 < x.1 := by
    filter_upwards [h.valid, h.scale.eventually_gt_atTop 0, h.pos] with x hv hs hp
    exact ⟨hv, by exact_mod_cast pos_of_mul_pos_left hs hp.le⟩
  obtain ⟨a, ha', hu⟩ := h.uniform_curve hf
  refine ProfileLimit.of_concave ha hc B.profile_rate ?_ ?_ ?_ ?_
  · filter_upwards [he] with x hx
    rw [hx.1.sampleEnergy_eq hx.2]
    have hr := curve_regular (B := B) hx.1.cont (B.fit Xs x)
    exact ⟨hr.2, fun t => (hr.1 t trivial).differentiableAt⟩
  · filter_upwards [hu] with x hx
    exact sub_eq_zero.mp (abs_nonpos_iff.mp (by simpa using hx 0))
  · intro t
    have hv := (show AnalyticAt ℝ B.profileEnergy t from ha t trivial).continuousAt.tendsto
    have hs : Tendsto (fun z => B.sampleEnergy Xs z.1 z.2 - B.profileEnergy z.2)
        (l ×ˢ 𝓝 t) (𝓝 0) := by
      have ht := (tendsto_snd (f := l) (g := 𝓝 t)).abs.mul (ha'.comp tendsto_fst)
      rw [mul_zero] at ht
      refine tendsto_iff_norm_sub_tendsto_zero.mpr
        (squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ ht)
      filter_upwards [tendsto_fst.eventually hu] with z hz
      rw [sub_zero, norm_eq_abs]
      exact hz _
    simpa only [Function.comp_def, zero_add, sub_add_cancel] using hs.add (hv.comp tendsto_snd)
  have hs : Tendsto (fun z => (B.sampleEnergy Xs z.1 z.2 - B.profileEnergy z.2) / z.2)
      (l ×ˢ atTop) (𝓝 0) := by
    refine tendsto_iff_norm_sub_tendsto_zero.mpr (squeeze_zero'
      (Eventually.of_forall fun _ => norm_nonneg _) ?_ (ha'.comp tendsto_fst))
    filter_upwards [tendsto_fst.eventually hu, tendsto_snd.eventually
      (eventually_gt_atTop (0:ℝ))] with z hz hp
    rw [sub_zero, norm_eq_abs, abs_div, div_le_iff₀ (abs_pos.mpr (ne_of_gt hp)), mul_comm]
    exact hz _
  simpa only [Function.comp_def, zero_add, sub_div, sub_add_cancel] using
    hs.add (B.profile_rate.comp tendsto_snd)

end Tempering

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

/-- Full-axis convergence on arbitrary observation spaces. -/
theorem sample_profile (B : Basin q) (hiid : IsIIDSample q Xs P)
    (hint : Integrable B.reference q) :
    ProfileLimit (inProbability P) B.profileEnergy (B.sampleEnergy Xs) B.loss :=
  (B.tempering_invLog hiid one_pos).profile_limit (B.fit_tendsto hiid hint)

theorem diagram_limit (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) :
    ProfileLimit (inProbability P) (B.diagram C) (B.sampleDiagram C Xs) (B.loss-C.loss) :=
  (B.sample_profile hiid hl).sub (C.sample_profile hiid hr)

/-- Simultaneous pathwise limit, independent of the chosen basin pair,
the priors and the finite number of crossings. -/
theorem diagrams_ae [Finite X] [Nonempty X] [MeasurableSingletonClass X]
    (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ B C : Basin q, ProfileLimit (Filter.map (fun n : ℕ => (n, ω)) atTop)
      (B.diagram C) (B.sampleDiagram C Xs) (B.loss-C.loss) := by
  let := Fintype.ofFinite X
  filter_upwards [ae_tempering_all hiid, Frequencies.tame hiid] with ω ht hw B C
  have hn : Tendsto Prod.fst (Filter.map (fun n : ℕ => (n, ω)) atTop) atTop :=
    tendsto_map' tendsto_id
  have h (D : Basin q) := (ht D (invLog 1) 1 (tendsto_map'_iff.mp (invLog_mul _ hn))
    (tendsto_map'_iff.mp (invLog_scale one_pos hn))).profile_limit
      (tendsto_map' (D.fit_limit hw))
  exact (h B).sub (h C)

/-- Implicit diagram for a fixed pair with arbitrary extra log prior odds
r on B. A high r counteracts the fact that C has lower loss. -/
theorem diagram_matching (hiid : IsIIDSample q Xs P) (hl : Integrable B.reference q)
    (hr : Integrable C.reference q) (hd : C.loss < B.loss) :
    (exceptional (B.diagram C)).Finite ∧ ∀ r : ℝ, (roots (B.diagram C) r).Finite ∧
      (r ∉ exceptional (B.diagram C) → ∀ᶠ δ in 𝓝[>] (0:ℝ), ∀ᶠ x in inProbability P,
        BijOn (locate (B.diagram C) (B.sampleDiagram C Xs x) r δ)
          (roots (B.diagram C) r) (roots (B.sampleDiagram C Xs x) r) ∧
        StrictMonoOn (locate (B.diagram C) (B.sampleDiagram C Xs x) r δ)
          (roots (B.diagram C) r) ∧
        ∀ t ∈ roots (B.diagram C) r, Branch (B.diagram C) (B.sampleDiagram C Xs x) r δ t) := by
  have h := diagram_limit hiid hl hr
  exact ⟨h.finite_exceptional (sub_pos.mpr hd), fun r =>
    ⟨h.finite (sub_pos.mpr hd) r, h.matching (sub_pos.mpr hd)⟩⟩

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_sampleDiagram (B C : Basin q) (hiid : IsIIDSample q Xs P) (n : ℕ) (t : ℝ) :
    AEMeasurable (fun ω => B.sampleDiagram C Xs (n, ω) t) P :=
  (B.measurable_energy hiid (t/n) n).sub (C.measurable_energy hiid (t/n) n)

/-! ## Large shifts and the Watanabe correction -/

section Population

omit [MeasurableSpace Ω] [IsProbabilityMeasure P]

theorem population_profile (B : Basin q) :
    ProfileLimit atTop B.profileEnergy (fun _ : ℝ => B.profileEnergy) B.loss := by
  obtain ⟨ha, hc⟩ := curve_regular (B := B) B.standing.conditionI.continuousOn_K B.loss
  have hh : AnalyticOnNhd ℝ B.profileEnergy univ := ha
  exact ProfileLimit.of_concave ha hc B.profile_rate
    (Eventually.of_forall fun _ => ⟨hc, fun t => (hh t trivial).differentiableAt⟩)
    (Eventually.of_forall fun _ => rfl)
    (fun t => (hh t trivial).continuousAt.tendsto.comp tendsto_snd)
    (B.profile_rate.comp tendsto_snd)

/-- Complexity penalty through the constant term. -/
def complexity (B : Basin q) (t : ℝ) :=
  -log (laplaceScale B.lam B.m t) - log B.amplitude

theorem complexity_eq (B : Basin q) {t : ℝ} (ht : 1 < t) :
    B.complexity t = B.lam * log t - ((B.m:ℝ) - 1) * log (log t) - log B.amplitude := by
  have hp := one_pos.trans ht
  rw [complexity, laplaceScale,
    log_mul (rpow_pos_of_pos hp _).ne' (rpow_pos_of_pos (log_pos ht) _).ne',
    log_rpow hp, log_rpow (log_pos ht)]
  ring

theorem profile_error (B : Basin q) : Tendsto (fun t =>
    B.profileEnergy t - t * B.loss - B.complexity t) atTop (𝓝 0) := by
  have h := (B.amplitude_limit.log B.amplitude_pos.ne').const_sub (log B.amplitude)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop (1:ℝ), B.amplitude_limit.eventually
    (lt_mem_nhds B.amplitude_pos)] with t ht he
  have hp := (div_pos_iff_of_pos_right (laplaceScale_pos ht)).mp he
  rw [log_div hp.ne' (laplaceScale_pos ht).ne', profileEnergy_eq, complexity]
  ring

variable {J : Type*} {k : Filter J} {s u : J → ℝ} {d : ℝ}

/-- Evaluate the complexity penalty at the elementary leading crossing
s/d. The resulting error vanishes, even for a random crossing u. -/
theorem complexity_replace (B : Basin q) (hd : 0 < d) (hs : Tendsto s k atTop)
    (hu : Tendsto (fun i => u i / s i) k (𝓝 (1 / d))) :
    Tendsto (fun i => B.complexity (u i) - B.complexity (s i / d)) k (𝓝 0) := by
  have hm := hu.mul_const d
  rw [div_mul_cancel₀ _ hd.ne'] at hm
  have he := B.scale_ratio (hs.atTop_div_const hd) hm one_pos
  rw [one_rpow] at he
  have hv : Tendsto (fun i => laplaceScale B.lam B.m (u i) /
      laplaceScale B.lam B.m (s i / d)) k (𝓝 1) := by
    refine he.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with i hi
    rw [show s i / d * (u i / s i * d) = u i by field_simp]
  have ht := (hv.log one_ne_zero).neg
  rw [log_one, neg_zero] at ht
  refine ht.congr' ?_
  filter_upwards [(hs.atTop_div_const hd).eventually_gt_atTop 1,
    hv.eventually (lt_mem_nhds one_pos)] with i hi hp
  have hp' := (div_pos_iff_of_pos_right (laplaceScale_pos hi)).mp hp
  rw [log_div hp'.ne' (laplaceScale_pos hi).ne', complexity, complexity]
  ring

/-- Exact population crossing for large log prior odds. -/
def populationRoot (B C : Basin q) (r : ℝ) := highRoot (B.diagram C) r (B.loss-C.loss)

/-- Explicit threshold multiplied by the loss gap. -/
def budget (B C : Basin q) (r : ℝ) :=
  r - (B.complexity (r/(B.loss-C.loss)) - C.complexity (r/(B.loss-C.loss)))

/-- For large prior odds, the *unique* threshold has an expansion
through its constant term. -/
theorem population_crossing (hd : C.loss < B.loss) :
    (∀ᶠ r in atTop, Global (B.diagram C) r (B.populationRoot C r)) ∧
    Tendsto (fun r => B.populationRoot C r * (B.loss-C.loss) - B.budget C r) atTop (𝓝 0) := by
  have hp := sub_pos.mpr hd
  have h := B.population_profile.sub C.population_profile
  obtain ⟨R, hR⟩ := h.high hp
  have he : ∀ᶠ r in atTop, Global (B.diagram C) r (B.populationRoot C r) := by
    filter_upwards [hR, eventually_ge_atTop R] with r hr hu
    exact (hr r hu).1
  obtain ⟨ht, hu⟩ := h.high_limit hp (tendsto_id (α := ℝ))
  have hv (D : Basin q) := (D.profile_error.comp ht).add (D.complexity_replace hp tendsto_id hu)
  have hl := (hv C).sub (hv B)
  simp only [add_zero, sub_self] at hl
  refine ⟨he, hl.congr' ?_⟩
  filter_upwards [he] with r hr
  have hi := hr.value
  simp only [populationRoot, diagram, Pi.sub_apply] at hi
  simp only [Function.comp_apply, id_eq, populationRoot, diagram, budget]
  linarith only [hi]

end Population

/-- Empirical effective sample size at the large-odds crossing. -/
def empiricalRoot (B C : Basin q) (Xs : ℕ → Ω → X) (s : ℕ × Ω → ℝ) (x : ℕ × Ω) :=
  highRoot (B.sampleDiagram C Xs x) (s x) (B.loss-C.loss)

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem measurable_empiricalRoot (B C : Basin q) (hiid : IsIIDSample q Xs P)
    (s : ℕ × Ω → ℝ) (n : ℕ) (hs : AEMeasurable (fun ω => s (n, ω)) P) :
    AEMeasurable (fun ω => B.empiricalRoot C Xs s (n, ω)) P :=
  Crossing.measurable_cut (E := fun ω t => B.sampleDiagram C Xs (n, ω) t - s (n, ω))
    (hs.div_const _) (fun t => (B.measurable_sampleDiagram C hiid n t).sub hs)

variable {s : ℕ × Ω → ℝ}

/-- Globally unique for *all* sufficiently large prior shifts on the
same high-probability event. -/
theorem global_switch (hiid : IsIIDSample q Xs P)
    (hl : Integrable B.reference q) (hr : Integrable C.reference q) (hd : C.loss < B.loss) :
    ∃ R : ℝ, ∀ᶠ x in inProbability P, ∀ r ≥ R, Global (B.sampleDiagram C Xs x) r
      (highRoot (B.sampleDiagram C Xs x) r (B.loss-C.loss)) := by
  obtain ⟨R, hR⟩ := (diagram_limit hiid hl hr).high (sub_pos.mpr hd)
  exact ⟨R, hR.mono fun _ h r hr => (h r hr).1⟩

/-- Absolute error of the Watanabe penalty with the *sample* reference
retained. The effective sample size can increase arbitrarily slowly. -/
theorem sample_error {u : ℕ × Ω → ℝ} (B : Basin q) (hiid : IsIIDSample q Xs P)
    (ht : Tendsto u (inProbability P) atTop)
    (hb : Tendsto (fun x => u x / x.1) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => B.sampleEnergy Xs x (u x) - u x * B.fit Xs x - B.complexity (u x))
      (inProbability P) (𝓝 0) := by
  have hs : Tendsto (fun x => x.1 * (u x / x.1)) (inProbability P) atTop := by
    refine ht.congr' ?_
    filter_upwards [horizon.eventually_gt_atTop 0] with x hx
    exact (mul_div_cancel₀ _ (by positivity : (x.1:ℝ) ≠ 0)).symm
  have h := (B.tempering hiid hb hs).energy_limit.sub_const (-log B.amplitude)
  rw [sub_self] at h
  refine h.congr' ?_
  filter_upwards [horizon.eventually_gt_atTop 0] with x hx
  have h₁ : (x.1:ℝ) ≠ 0 := by positivity
  rw [approximation,sampleEnergy,complexity,mul_div_cancel₀ _ h₁,← mul_assoc,div_mul_cancel₀ _ h₁]
  ring

/-- Empirical location through the constant term, with a random loss
denominator. The shift may be adaptive and sublinear in sample size. -/
theorem empirical_crossing (hiid : IsIIDSample q Xs P)
    (hl : Integrable B.reference q) (hr : Integrable C.reference q) (hd : C.loss < B.loss)
    (hs : Tendsto s (inProbability P) atTop)
    (hb : Tendsto (fun x => s x / x.1) (inProbability P) (𝓝 0)) :
    Tendsto (fun x => B.empiricalRoot C Xs s x * (B.fit Xs x-C.fit Xs x) - B.budget C (s x))
      (inProbability P) (𝓝 0) := by
  have hp := sub_pos.mpr hd
  obtain ⟨ht, hu⟩ := (diagram_limit hiid hl hr).high_limit hp hs
  have hb' : Tendsto (fun x => B.empiricalRoot C Xs s x / x.1) (inProbability P) (𝓝 0) := by
    have h := hu.mul hb
    rw [mul_zero] at h
    refine h.congr' ?_
    filter_upwards [hs.eventually_gt_atTop 0] with x hx
    exact div_mul_div_cancel₀ hx.ne'
  have hv (D : Basin q) := (D.sample_error hiid ht hb').add (D.complexity_replace hp hs hu)
  have he := (hv C).sub (hv B)
  simp only [add_zero, sub_self] at he
  obtain ⟨R, hR⟩ := global_switch hiid hl hr hd
  refine he.congr' ?_
  filter_upwards [hR, hs.eventually_ge_atTop R] with x hx hy
  have h := (hx _ hy).value
  simp only [sampleDiagram, Pi.sub_apply] at h
  simp only [empiricalRoot, sampleDiagram, budget]
  linarith only [h]

/-- Under arbitrary diverging log prior shifts, even superlinear ones,
the log odds have a prescribed limit exactly on this temperature scale. -/
theorem global_odds_iff (hiid : IsIIDSample q Xs P)
    (hl : Integrable B.reference q) (hr : Integrable C.reference q) (hd : C.loss < B.loss)
    (hs : Tendsto s (inProbability P) atTop) (hb : ∀ᶠ x in inProbability P, 0 ≤ b x) (a : ℝ) :
    Tendsto (fun x => B.energy (b x) Xs x - C.energy (b x) Xs x - s x)
      (inProbability P) (𝓝 a) ↔
    Tendsto (fun x => x.1 * b x - B.empiricalRoot C Xs s x)
      (inProbability P) (𝓝 (a / (B.loss - C.loss))) := by
  unfold empiricalRoot
  rw [← (diagram_limit hiid hl hr).high_iff (sub_pos.mpr hd) hs
    (u := fun x => x.1 * b x) (hb.mono fun _ hx => mul_nonneg (Nat.cast_nonneg _) hx) a]
  refine tendsto_congr' ?_
  filter_upwards [horizon.eventually_gt_atTop 0] with x hx
  have he : (x.1:ℝ) ≠ 0 := by positivity
  simp only [sampleDiagram, Pi.sub_apply, sampleEnergy, mul_div_cancel_left₀ _ he]

end Rati.SLT.Phase.Basin
