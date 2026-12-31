/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Analytic.Universal
import RatiSLT.Analytic.Expectation
import RatiSLT.Phase.LogAverage

/-!
# Almost sure cumulative Bayes generalization, at two moments

The same empirical likelihood supplies the forecasts, the evidence
and the martingale innovations. The proof needs neither a realizable
reference nor a bounded log ratio. Its input from resolution is the
uniform relative fluctuation at one draw and at the observation date.
Evaluating the partition function at half the inverse temperature
then bounds the logarithm of a posterior exponential moment.

At inverse temperature one the predictable loss is exactly Wat09
Definition 6.5. For general positive powers the telescoping score
uses the same power on the next draw as on the preceding draws.
-/

noncomputable section
namespace Rati.SLT.Phase.Basin

open MeasureTheory ProbabilityTheory Filter Topology Real Set SingularLearningTheory Function

open Sequential LogAverage

variable {X Ω : Type*} [mx : MeasurableSpace X] {q : Measure X}
  (B : Basin q) {Xs : ℕ → Ω → X} {β : ℝ}

local notation "K" => excessLoss q B.p B.w₀
local notation "μ" => priorMeasure B.φ B.W
local notation "Lx" => logDensityRatio B.p B.w₀

/-- Posterior prediction relative to the reference, using the same
likelihood power as for the evidence. -/
def prediction (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (x : X) :=
  ∫ w, exp (-(β * Lx x w)) ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs n ω

/-- Expected negative log of the posterior predictive factor. -/
def predictiveLoss (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  -∫ x, log (B.prediction β Xs n ω x) ∂q

theorem predictiveLoss_one (Xs : ℕ → Ω → X) :
    B.predictiveLoss 1 Xs = bayesGeneralizationError q B.p B.w₀ B.W B.φ 1 Xs := by
  funext n ω
  simp [predictiveLoss, prediction, bayesGeneralizationError]

theorem posterior_statistic (Xs : ℕ → Ω → X) (β : ℝ) (n : ℕ) (ω : Ω)
    (g : (Fin B.d → ℝ) → ℝ) :
    ∫ w, g w ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs n ω =
      (∫ w, g w * exp (β * B.statistic Xs (n, ω) w) ∂μ) / B.relative β Xs (n, ω) := by
  rw [B.tilt Xs (n, ω), integral_expMeasure_eq_ratio _
    ((B.measurable_loss Xs (n, ω)).const_mul _), ← B.mgf_relative]
  have he (w) : β * B.statistic Xs (n, ω) w =
      -(n * β * empiricalExcessLoss B.p B.w₀ Xs n ω w) := by simp [statistic]; ring
  simp only [mgf, he]

theorem statistic_sum (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (w : Fin B.d → ℝ) :
    B.statistic Xs (n, ω) w = -(∑ j ∈ Finset.range n, Lx (Xs j ω) w) := by
  obtain rfl | hn := Nat.eq_zero_or_pos n
  · simp [statistic, empiricalExcessLoss]
  simp only [statistic, empiricalExcessLoss, mul_div_cancel₀ _ (by positivity : (n:ℝ) ≠ 0)]

/-- Updating by one fresh observation, including the first one. -/
theorem prediction_update (Xs : ℕ → Ω → X) (β : ℝ) (n : ℕ) (ω : Ω) :
    B.prediction β Xs n ω (Xs n ω) =
      B.relative β Xs (n+1,ω) / B.relative β Xs (n, ω) := by
  rw [prediction, B.posterior_statistic, ← B.mgf_relative Xs (n+1,ω)]
  unfold mgf
  congr 1
  refine integral_congr_ae (.of_forall fun w => ?_)
  dsimp only
  rw [← exp_add, B.statistic_sum, B.statistic_sum, Finset.sum_range_succ]
  congr 1
  ring

section Measurability
variable [m : MeasurableSpace Ω] {P : Measure Ω}

theorem statistic_measurable (hiid : IsIIDSample q Xs P) (n : ℕ) :
    Measurable[(past hiid n).prod inferInstance]
      (fun z : Ω × (Fin B.d → ℝ) => B.statistic Xs (n,z.1) z.2) := by
  have hp (i : ℕ) (h : i < n) := observed hiid h
  let : MeasurableSpace Ω := past hiid n
  simp only [B.statistic_sum]
  refine (Finset.measurable_fun_sum (Finset.range n)
    (f := fun i (z : Ω × (Fin B.d → ℝ)) => Lx (Xs i z.1) z.2) fun i hi => ?_).neg
  exact (measurable_uncurry_logDensityRatio B.standing.measurable B.w₀).comp
    (((hp i (Finset.mem_range.mp hi)).comp measurable_fst).prodMk measurable_snd)

theorem relative_predictable (hiid : IsIIDSample q Xs P) (n : ℕ)
    {b : Ω → ℝ} (hb : Measurable[past hiid n] b) :
    Measurable[past hiid n] (fun ω => B.relative (b ω) Xs (n, ω)) := by
  have hs := B.statistic_measurable hiid n
  let : MeasurableSpace Ω := past hiid n
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal B.prior_integrable.2
  simp only [← B.mgf_relative, mgf]
  have hp := (hb.comp (measurable_fst (β := Fin B.d → ℝ))).mul hs
  exact hp.exp.stronglyMeasurable.integral_prod_right' |>.measurable

theorem prediction_measurable (hiid : IsIIDSample q Xs P) (n : ℕ)
    {b : Ω → ℝ} (hb : Measurable[past hiid n] b) :
    Measurable[(past hiid n).prod mx] (fun z : Ω × X => B.prediction (b z.1) Xs n z.1 z.2) := by
  have hs := B.statistic_measurable hiid n
  have hr := B.relative_predictable hiid n hb
  let : MeasurableSpace Ω := past hiid n
  let : IsFiniteMeasure μ := isFiniteMeasure_withDensity_ofReal B.prior_integrable.2
  simp only [prediction, B.posterior_statistic]
  have hf : Measurable (fun z : (Ω × X) × (Fin B.d → ℝ) => Lx z.1.2 z.2) :=
    (measurable_uncurry_logDensityRatio B.standing.measurable B.w₀).comp
      ((measurable_snd.comp measurable_fst).prodMk measurable_snd)
  have hp : Measurable (fun z : (Ω × X) × (Fin B.d → ℝ) => (z.1.1,z.2)) :=
    (measurable_fst.comp measurable_fst).prodMk measurable_snd
  have hg := hs.comp hp
  have ha : Measurable (fun z : (Ω × X) × (Fin B.d → ℝ) => z.1.1) :=
    measurable_fst.comp measurable_fst
  have hm := hb.comp ha
  have hz := ((hm.mul hf).neg.exp.mul (hm.mul hg).exp).stronglyMeasurable
    |>.integral_prod_right' (ν := μ) |>.measurable
  have hd := hz.div (hr.comp (show Measurable (fun z : Ω × X => z.1) from measurable_fst))
  exact hd

end Measurability

private lemma exp_interpolation {s A y : ℝ} (hs : 0 < s) (hs' : s ≤ 1) :
    exp (-(s*A)) * exp y ≤ (1-s) + s * exp (-A) * exp (|y|/s) := by
  have he := convexOn_exp.2 (mem_univ (0:ℝ)) (mem_univ (-A + |y|/s))
    (sub_nonneg.mpr hs') hs.le (sub_add_cancel _ _)
  simp only [smul_eq_mul, mul_zero, zero_add, exp_zero, mul_one, mul_add,
    mul_div_cancel₀ _ hs.ne'] at he
  rw [← exp_add, mul_assoc, ← exp_add]
  exact (exp_le_exp.mpr (by linarith [le_abs_self y])).trans he

private lemma log_interpolation {W : Type*} [MeasurableSpace W] {ν : Measure W}
    [IsProbabilityMeasure ν] {Y : W → ℝ} {s A : ℝ} (hs : 0 < s) (hs' : s ≤ 1)
    (hi : Integrable (fun w => exp (Y w)) ν)
    (hm : Integrable (fun w => exp (|Y w| / s)) ν)
    (hb : (∫ w, exp (|Y w| / s) ∂ν) ≤ exp A) :
    |log (∫ w, exp (Y w) ∂ν)| ≤ s*A := by
  let u (w : W) := (1-s) + s * exp (-A) * exp (|Y w| / s)
  have hu : Integrable u ν := (integrable_const _).add (hm.const_mul _)
  have ht : (∫ w, u w ∂ν) ≤ 1 := by
    unfold u
    rw [integral_add (integrable_const _) (hm.const_mul _),
      integral_const, probReal_univ, one_smul, integral_const_mul]
    have h := mul_le_mul_of_nonneg_left hb (show 0 ≤ s * exp (-A) by positivity)
    rw [mul_assoc _ _ (exp A), ← exp_add, neg_add_cancel, exp_zero, mul_one] at h
    linarith
  have h₁ := integral_mono (hi.const_mul (exp (-(s*A)))) hu
    (fun w => exp_interpolation (y := Y w) hs hs')
  have h₂ := integral_mono (integrable_const (2:ℝ)) ((hi.const_mul (exp (s*A))).add hu)
    (fun w => by
      have hl : exp (-(s*A)) * exp (-Y w) ≤ u w := by
        simpa only [abs_neg] using exp_interpolation (y := -Y w) (A := A) hs hs'
      change 2 ≤ exp (s*A) * exp (Y w) + u w
      rw [← exp_add] at hl ⊢
      linarith [add_one_le_exp (s*A + Y w), add_one_le_exp (-(s*A) + -Y w)])
  rw [integral_const_mul, exp_neg, ← div_eq_inv_mul] at h₁
  rw [integral_const, probReal_univ, one_smul,
    integral_add' (hi.const_mul _) hu, integral_const_mul] at h₂
  have hp : exp (-(s*A)) ≤ ∫ w, exp (Y w) ∂ν := by
    rw [exp_neg, ← one_div, div_le_iff₀ (exp_pos _), mul_comm]
    linarith
  exact abs_le.mpr ⟨(le_log_iff_exp_le ((exp_pos _).trans_le hp)).mpr hp,
    (log_le_iff_le_exp ((exp_pos _).trans_le hp)).mpr ((div_le_one (exp_pos _)).mp (h₁.trans ht))⟩

variable [IsProbabilityMeasure q]

/-- An observation-only integrable envelope for the squared log
density ratio divided by the population loss. Null sets of parameters
are taken with respect to the actual prior. -/
theorem fresh_envelope :
    ∃ U : X → ℝ, Measurable U ∧ (∀ x, 0 < U x) ∧ Integrable U q ∧
      ∀ᵐ x ∂q, ∀ᵐ w ∂μ, Lx x w ^ 2 ≤ U x * K w := by
  obtain ⟨u, hm, hu, hi, hh⟩ := B.step_budget
  have h (k : ℕ) : ∀ᵐ x ∂q, u x ≤ k → (fun _ : ℕ => x) ∈ B.gauge.good 1 (√k) := by
    have hk : MeasurableSet {x | u x ≤ k → (fun _ : ℕ => x) ∈ B.gauge.good 1 (√k)} := by
      simp only [imp_iff_not_or]
      exact (measurableSet_le hm measurable_const).compl.union
        ((show Measurable (fun x : X => fun _ : ℕ => x) from Measurable.of_eval
          fun _ => measurable_id) (B.gauge.measurable _ _))
    have h₀ := (Stream.iid q).measurePreserving 0
    have he := ae_map_iff (show AEMeasurable (Stream.obs 0) (Stream.law q) from
      h₀.measurable.aemeasurable) hk
    rw [h₀.map_eq] at he
    apply he.mpr
    filter_upwards [hh] with z hz he'
    exact (B.gauge.past 1 _ z _ (fun j hj => by
      rw [Nat.eq_zero_of_le_zero (by omega : j ≤ 0)]; rfl)).mp
        (B.gauge.mono _ _ _ (sqrt_le_sqrt he') hz)
  obtain ⟨M, hM⟩ := B.standing.compact.exists_bound_of_continuousOn
    B.standing.conditionI.continuousOn_K
  refine ⟨fun x => 2 * (u x + 1 + |M|), by fun_prop,
    fun x => by have := hu x; positivity,
    ((hi.add (integrable_const _)).add (integrable_const _)).const_mul _, ?_⟩
  have ha : ∀ᵐ w ∂μ, w ∈ B.W :=
    ae_iff.mpr (withDensity_absolutelyContinuous _ _
      (ae_iff.mp (ae_restrict_mem B.standing.compact.measurableSet)))
  filter_upwards [ae_all_iff.mpr h] with x hx
  have hc : B.Controlled 1 (√⌈u x⌉₊) (fun _ => x) := hx _ (Nat.le_ceil (u x))
  filter_upwards [hc,ha] with w hw hw'
  have hk := B.standing.rfv.excessLoss_nonneg w hw'
  have hm' : K w ≤ |M| := (le_abs_self _).trans ((hM w hw').trans (le_abs_self M))
  simp only [fluctuation, Finset.sum_range_one] at hw
  have hs := pow_le_pow_left₀ (abs_nonneg _) hw 2
  rw [sq_abs, mul_pow, sq_sqrt (Nat.cast_nonneg _), sq_sqrt hk] at hs
  nlinarith [mul_le_mul_of_nonneg_right (Nat.ceil_lt_add_one (hu x)).le hk,
    mul_le_mul_of_nonneg_right hm' hk, sq_nonneg (Lx x w - 2*K w)]

private lemma young {y k n u s a : ℝ} (hβ : 0 < β) (hs : 0 < s) (ha : 0 ≤ a)
    (hn : 0 ≤ n) (hk : 0 ≤ k) (hy : y ^ 2 ≤ u * k) (hu : u ≤ a * n * s ^ 2) :
    |-(β*y)| / s ≤ β*(a + n*k/4) := by
  have hv : (|y| / s)^2 ≤ a*n*k := by
    rw [div_pow, sq_abs, div_le_iff₀ (by positivity)]
    exact hy.trans ((mul_le_mul_of_nonneg_right hu hk).trans_eq (by ring))
  have h : |y| / s ≤ a + n*k/4 := by
    apply le_of_sq_le_sq _ (by positivity)
    nlinarith [sq_nonneg (a - n*k/4)]
  rw [abs_neg, abs_mul, abs_of_pos hβ, mul_div_assoc]
  exact mul_le_mul_of_nonneg_left h hβ.le

variable {B}

omit [IsProbabilityMeasure q] in
/-- Upper bound on a fresh exponential moment in terms of the
partition function at half the power, on a single good history. -/
theorem Valid.exponential_bound {n : ℕ} {ω : Ω} {D a : ℝ}
    (hv : B.Valid Xs (n, ω)) (hβ : 0 < β)
    (hd : B.Deviation Xs (n, ω) D) (hp : 0 ≤ D)
    {g : (Fin B.d → ℝ) → ℝ} (hg : ContinuousOn g B.W)
    (hb : ∀ᵐ w ∂μ, g w ≤ β * (a + n * K w / 4)) :
    (∫ w, exp (g w) ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs n ω) ≤
      exp (β * (a + D/4)) * B.relative (β / 2) Xs (n, ω) / B.relative β Xs (n, ω) := by
  rw [B.posterior_statistic]
  refine div_le_div_of_nonneg_right ?_ (hv.positive β).le
  rw [← B.mgf_relative, mgf, ← integral_const_mul]
  have hi : Integrable (fun w => exp (g w) * exp (β * B.statistic Xs (n, ω) w)) μ :=
    B.integrable_prior ((continuous_exp.comp_continuousOn hg).mul
      (continuous_exp.comp_continuousOn (continuousOn_const.mul
        (continuousOn_const.mul hv.cont).neg)))
  refine integral_mono_ae hi ((hv.integrable _).const_mul _) ?_
  have he : ∀ᵐ w ∂priorMeasure B.φ B.W, w ∈ B.W ∧ B.φ w ≠ 0 →
      |n * (empiricalExcessLoss B.p B.w₀ Xs n ω w - K w)| ≤ 1/2 * n * K w + D / (4 * (1/2)) :=
    ae_iff.mpr (withDensity_absolutelyContinuous _ _ (ae_iff.mp
      ((hd.envelope B hp (show (0:ℝ) < 1/2 by norm_num)).mono
        fun _ hw h => hw h.2)))
  have ha' : ∀ᵐ w ∂priorMeasure B.φ B.W, w ∈ B.W ∧ B.φ w ≠ 0 := by
    refine (ae_withDensity_iff' B.prior_integrable.aemeasurable.ennreal_ofReal).mpr ?_
    filter_upwards [ae_restrict_mem B.standing.compact.measurableSet] with w hw hh
    exact ⟨hw, fun h => hh (by simp [h])⟩
  filter_upwards [he, ha', hb] with w hW hw hh
  rw [← exp_add, ← exp_add, exp_le_exp]
  unfold statistic
  dsimp
  linarith [mul_le_mul_of_nonneg_left (abs_le.mp (hW hw)).1 hβ.le]

omit [IsProbabilityMeasure q] in
theorem Valid.fresh_moment {n : ℕ} {ω : Ω} {x : X} {U D a s : ℝ}
    (hv : B.Valid Xs (n, ω)) (hβ : 0 < β) (hs : 0 < s) (ha : 0 ≤ a)
    (hd : B.Deviation Xs (n, ω) D) (hp : 0 ≤ D)
    (hx : ContinuousOn (logDensityRatio B.p B.w₀ x) B.W)
    (hb : ∀ᵐ w ∂priorMeasure B.φ B.W, logDensityRatio B.p B.w₀ x w ^ 2 ≤
      U * excessLoss q B.p B.w₀ w) (hu : U ≤ a * n * s ^ 2) :
    (∫ w, exp (|-(β * logDensityRatio B.p B.w₀ x w)| / s)
      ∂posteriorMeasure B.p B.w₀ B.W B.φ β Xs n ω) ≤
      exp (β * (a + D/4)) * B.relative (β / 2) Xs (n, ω) / B.relative β Xs (n, ω) := by
  refine hv.exponential_bound hβ hd hp
    ((continuousOn_const.mul hx).neg.abs.div_const _) ?_
  have he : ∀ᵐ w ∂μ, w ∈ B.W :=
    ae_iff.mpr (withDensity_absolutelyContinuous _ _
      (ae_iff.mp (ae_restrict_mem B.standing.compact.measurableSet)))
  filter_upwards [hb,he] with w h hw
  exact young hβ hs ha (Nat.cast_nonneg _) (B.standing.rfv.excessLoss_nonneg w hw) h hu

omit [IsProbabilityMeasure q] in
theorem Valid.log_relative {x : ℕ × Ω} (hv : B.Valid Xs x) (β : ℝ) :
    log (B.relative β Xs x) = -(B.penalty x.1 + B.residual β Xs x) := by
  have he := freeEnergy_eq_add_neg_log_normalizedEvidence B.standing.compact.measurableSet
    hv.pos B.standing.mem B.φ β (hv.positive β)
  have hh := B.energy_eq β Xs x
  unfold energy fit at hh
  unfold relative
  linarith

private lemma scale_choice {n : ℕ} {U : ℝ} (hn : 1 ≤ n) (hu : 0 < U) :
    let r := U / (n+2)
    U ≤ 3 * (1+r) * n * (min 1 (√r))^2 := by
  intro r
  have hr : 0 < r := by unfold r; positivity
  have hm : (1:ℝ) ≤ n := by exact_mod_cast hn
  have he : U = r * (n+2) := (div_mul_cancel₀ _ (by positivity)).symm
  have hl : U ≤ 3*r*n := he.le.trans (by nlinarith)
  rcases le_total 1 (√r) with h | h
  · rw [min_eq_left h, one_pow]; linarith
  · rw [min_eq_right h, sq_sqrt hr.le]
    nlinarith [mul_nonneg (sq_nonneg r) (Nat.cast_nonneg (α := ℝ) n)]

omit [IsProbabilityMeasure q] in
/-- An observation-wise bound on both tails of the log prediction. -/
theorem Valid.log_prediction {n : ℕ} {ω : Ω} {x : X} {U D A : ℝ}
    (hv : B.Valid Xs (n, ω)) (hβ : 0 < β) (hn : 1 ≤ n)
    (hd : B.Deviation Xs (n, ω) D) (hp : 0 ≤ D)
    (hr : B.residual β Xs (n, ω) - B.residual (β / 2) Xs (n, ω) ≤ A) (ha : 0 ≤ A)
    (hx : ContinuousOn (Lx x) B.W)
    (hb : ∀ᵐ w ∂μ, Lx x w ^ 2 ≤ U * K w) (hu : 0 < U) :
    |log (B.prediction β Xs n ω x)| ≤ (β * (3 + D/4) + A) * √(U / (n+2)) +
      3 * β * (U / (n+2)) := by
  let r := U / (n+2)
  let s := min 1 (√r)
  let a := 3 * (1+r)
  have hr' : 0 < r := by unfold r; positivity
  have hs : 0 < s := lt_min one_pos (sqrt_pos.mpr hr')
  have ha' : 0 < a := by unfold a; positivity
  let := hv.probability β
  let Y (w : Fin B.d → ℝ) := -(β * Lx x w)
  have hm : ContinuousOn Y B.W := (continuousOn_const.mul hx).neg
  have he := (hv.fresh_moment hβ hs ha'.le hd hp hx hb (scale_choice hn hu)).trans (show
      exp (β * (a + D/4)) * B.relative (β / 2) Xs (n, ω) / B.relative β Xs (n, ω) ≤
        exp (β * (a + D/4) + A) from by
    rw [← log_le_log_iff (div_pos (mul_pos (exp_pos _) (hv.positive _))
      (hv.positive _)) (exp_pos _), Real.log_div (mul_pos (exp_pos _) (hv.positive _)).ne'
        (hv.positive _).ne', log_mul (exp_pos _).ne' (hv.positive _).ne', log_exp, log_exp,
        hv.log_relative, hv.log_relative]
    linarith)
  apply (log_interpolation (Y := Y) hs (min_le_left _ _)
    (hv.posterior_integrable β (continuous_exp.comp_continuousOn hm))
    (hv.posterior_integrable β (continuous_exp.comp_continuousOn (hm.abs.div_const _))) he).trans
  have h₁ := mul_le_mul_of_nonneg_right (show s ≤ √r from min_le_right _ _)
    (show 0 ≤ β * (3 + D/4) + A by positivity)
  have h₂ := mul_le_of_le_one_left (show 0 ≤ 3 * β * r by positivity)
    (show s ≤ 1 from min_le_left _ _)
  change s * (β * (3 * (1+r) + D/4) + A) ≤ (β * (3 + D/4) + A) * √r + 3 * β * r
  linarith

private theorem root_log (C : ℝ) :
    ∀ᶠ n in atTop, C * log (log (n:ℕ)) ≤ √√(clock n) / 2 := by
  have h0 : (0:ℝ) < 1/4 := by norm_num
  have ht := ((isLittleO_log_rpow_atTop h0).const_mul_left C).bound (half_pos one_pos)
  filter_upwards [Profile.log_top.eventually ht, Profile.log_top.eventually_ge_atTop 0,
    eventually_gt_atTop 0]
    with n he hn hn0
  simp only [Real.norm_eq_abs, one_div, abs_of_nonneg (rpow_nonneg hn _)] at he
  refine (le_abs_self _).trans (he.trans ?_)
  rw [sqrt_eq_rpow, sqrt_eq_rpow, ← rpow_mul (clock_pos n).le,
    show (1:ℝ)/2 * (1/2) = 4⁻¹ by norm_num, div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (rpow_le_rpow hn (log_le_log
    (by positivity) (by linarith)) (by positivity)) (by positivity)

variable (B)

/-- The whole local log partition function on one octave either side
of a common effective sample size, after removing the same penalty.
The comparison also works as β decreases to zero. -/
theorem octave (Xs : ℕ → Ω → X) :
    ∃ C ≥ (0 : ℝ), ∃ T : ℝ, ∀ (x : ℕ × Ω) (β γ D : ℝ),
      B.Valid Xs x → B.Deviation Xs x D → 0 ≤ D → 0 < β → T ≤ x.1 * β →
      γ ∈ Icc (β / 2) (2 * β) →
      |B.residual β Xs x - B.residual γ Xs x| ≤ C + 2 * D * β := by
  obtain ⟨C,T,h⟩ := B.deviation_error_scaled (Xs := Xs) (by norm_num : (0:ℝ) < 1/2)
    (by norm_num : (0:ℝ) < 2)
  refine ⟨2*|C|, by positivity, T, fun x β γ D hv hd hp hb ht hg => ?_⟩
  have hb' := mul_nonneg (Nat.cast_nonneg (α := ℝ) x.1) hb.le
  have h₁ := h x β D _ hv hd hp hb ht (by linarith) (by linarith)
  have h₂ := h x γ D _ hv hd hp ((half_pos hb).trans_le hg.1) ht
    (by linarith [mul_le_mul_of_nonneg_left hg.1 (Nat.cast_nonneg (α := ℝ) x.1)])
    (by linarith [mul_le_mul_of_nonneg_left hg.2 (Nat.cast_nonneg (α := ℝ) x.1)])
  rw [B.energy_eq, approximation, abs_le] at h₁ h₂
  rw [abs_le]
  constructor <;> linarith [le_abs_self C, mul_le_mul_of_nonneg_left hg.2 hp,
    mul_nonneg hp hb.le]

section Path
variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
/-- A pathwise envelope simultaneous over all bounded powers with
sufficient effective sample size. -/
theorem prediction_envelope (hiid : IsIIDSample q Xs P) {b : ℝ} (hb : 0 < b) :
    ∃ (U : X → ℝ) (s : Set X) (T : ℝ), Measurable U ∧ (∀ x, 0 < U x) ∧
      Integrable U q ∧ (∀ᵐ x ∂q, x ∈ s) ∧ ∀ᵐ ω ∂P, ∀ᶠ n : ℕ in atTop, ∀ β ∈ Ioc 0 b,
        T ≤ (n : ℝ) * β → ∀ x ∈ s, Fits n (3*b) (U x) (log (B.prediction β Xs n ω x)) := by
  obtain ⟨U,hU,hu,hi,he⟩ := B.fresh_envelope
  obtain ⟨D,hD,hd⟩ := B.deviation_lil hiid
  obtain ⟨C,hC,T,ht⟩ := B.octave Xs
  let s := {x | ContinuousOn (Lx x) B.W ∧ ∀ᵐ w ∂μ, Lx x w ^ 2 ≤ U x * K w}
  refine ⟨U, s, T, hU, hu, hi, B.standing.continuousOn.and he, ?_⟩
  filter_upwards [hd, B.ae_valid hiid] with ω hω hv
  filter_upwards [hω, eventually_ge_atTop 1,
    (tendsto_log_atTop.comp Profile.log_top).eventually_ge_atTop 1,
    root_log (3*b + C + 3*D*b)] with n hn hn' hl hr β hβ hT x hx
  change 1 ≤ log (log n) at hl
  let d := D * log (log n)
  have hp : 0 ≤ d := mul_nonneg hD.le (zero_le_one.trans hl)
  have ha := ht (n, ω) β (β/2) d (hv n) hn hp hβ.1 hT ⟨le_rfl, by linarith [hβ.1]⟩
  have hm : β * (3 + d/4) + (C + 2*d*β) ≤ √√(clock n) / 2 := by
    have h₀ := mul_le_mul_of_nonneg_right hβ.2 hp
    apply le_trans _ hr
    have h₁ := le_mul_of_one_le_right (show 0 ≤ 3*b+C by positivity) hl
    unfold d at *
    linarith [hβ.2, mul_nonneg hp hb.le]
  apply ((hv n).log_prediction hβ.1 hn' hn hp (le_trans (le_abs_self _) ha)
    (by have := hβ.1; positivity) hx.1 hx.2 (hu x)).trans
  exact add_le_add (mul_le_mul_of_nonneg_right hm (sqrt_nonneg _))
    (mul_le_mul_of_nonneg_right (by gcongr; exact hβ.2) (div_nonneg (hu x).le (by positivity)))

/-- Inverse temperature chosen before seeing the next draw. The
effective sample size may grow arbitrarily slowly. -/
structure Policy (hiid : IsIIDSample q Xs P) (b : ℕ → Ω → ℝ) : Prop where
  past_measurable : ∀ n, Measurable[past hiid n] (b n)
  bounded : ∃ u > (0 : ℝ), ∀ᵐ ω ∂P, ∀ᶠ n in atTop, b n ω ≤ u
  effective : ∀ᵐ ω ∂P, Tendsto (fun n => n * b n ω) atTop atTop

variable {b : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure q] [IsProbabilityMeasure P] in
theorem Policy.const (hiid : IsIIDSample q Xs P) (hβ : 0 < β) :
    Policy hiid (fun _ _ => β) :=
  ⟨fun _ => measurable_const, ⟨β, hβ, .of_forall fun _ => Eventually.of_forall fun _ => le_rfl⟩,
    .of_forall fun _ => tendsto_natCast_atTop_atTop.atTop_mul_const hβ⟩

/-- Realized and conditional scores agree on the logarithmic scale
even for data-dependent policies with no convergence in temperature. -/
theorem innovation (hiid : IsIIDSample q Xs P) (hb : Policy hiid b) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ Finset.range n,
      (log (B.prediction (b i ω) Xs i ω (Xs i ω)) + B.predictiveLoss (b i ω) Xs i ω)) /
        log n) atTop (𝓝 0) := by
  obtain ⟨u,hu,hh⟩ := hb.bounded
  obtain ⟨U,s,T,hU,hp,hi,hs,he⟩ := B.prediction_envelope hiid hu
  simp only [predictiveLoss, ← sub_eq_add_neg]
  refine LogAverage.law (f := fun n ω x => log (B.prediction (b n ω) Xs n ω x)) hiid
    (fun n => (B.prediction_measurable hiid n (hb.past_measurable n)).log)
      hU (fun x => (hp x).le) hi hs ?_
  filter_upwards [he, hh, hb.effective] with ω hω h₁ h₂
  refine ⟨3*u, by positivity, ?_⟩
  filter_upwards [hω, h₁, h₂.eventually_ge_atTop T, h₂.eventually_gt_atTop 0] with n hn h h' hp
  exact hn _ ⟨pos_of_mul_pos_right hp (Nat.cast_nonneg _), h⟩ h'

/-- The revision to yesterday's evidence at the end of day i. Both
terms are evaluated after the same i+1 observations. -/
def revision (Xs : ℕ → Ω → X) (b : ℕ → Ω → ℝ) (i : ℕ) (ω : Ω) :=
  log (B.relative (b (i+1) ω) Xs (i+1,ω)) - log (B.relative (b i ω) Xs (i+1,ω))

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem revision_identity {ω : Ω} (hv : ∀ n, B.Valid Xs (n, ω)) (b : ℕ → Ω → ℝ) (n : ℕ) :
    ∑ i ∈ Finset.range n, log (B.prediction (b i ω) Xs i ω (Xs i ω)) =
      log (B.relative (b n ω) Xs (n, ω)) - log B.mass -
        ∑ i ∈ Finset.range n, B.revision Xs b i ω := by
  have hz : B.relative (b 0 ω) Xs (0, ω) = B.mass := by
    simp [relative, normalizedEvidence, mass]
  induction n with
  | zero => simp [hz]
  | succ n ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, ih, B.prediction_update,
      Real.log_div ((hv _).positive _).ne' ((hv _).positive _).ne', revision]
    ring

/-- Pathwise sum of predictive losses, with the complete correction
for changing the temperature after observations. -/
theorem accounting (hiid : IsIIDSample q Xs P) (hb : Policy hiid b) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      ((∑ i ∈ Finset.range n, B.predictiveLoss (b i ω) Xs i ω) +
        log (B.relative (b n ω) Xs (n, ω)) - log B.mass -
        ∑ i ∈ Finset.range n, B.revision Xs b i ω) / log n) atTop (𝓝 0) := by
  filter_upwards [B.innovation hiid hb, B.ae_valid hiid] with ω he hv
  refine he.congr fun n => ?_
  rw [Finset.sum_add_distrib, B.revision_identity hv]
  ring

end Path

/-- One integrable function controls the absolute log factor on every
valid history. In particular all fresh-draw expectations above are
actual integrals, even before the asymptotic estimates take effect. -/
theorem prediction_domination_uniform (Xs : ℕ → Ω → X) :
    ∃ H : X → ℝ, Integrable H q ∧ (∀ x, 0 ≤ H x) ∧
      ∀ᵐ x ∂q, ∀ n ω, B.Valid Xs (n, ω) → ∀ β : ℝ,
        0 < B.prediction β Xs n ω x ∧ |log (B.prediction β Xs n ω x)| ≤ |β| * H x := by
  obtain ⟨U,_,hu,hi,he⟩ := B.fresh_envelope
  obtain ⟨M,hM⟩ := B.standing.compact.exists_bound_of_continuousOn
    B.standing.conditionI.continuousOn_K
  let H (x) := U x + |M|
  refine ⟨H, hi.add (integrable_const _), fun x => add_nonneg (hu x).le (abs_nonneg _), ?_⟩
  filter_upwards [he, B.standing.continuousOn] with x hx hc n ω hv β
  let ν := posteriorMeasure B.p B.w₀ B.W B.φ β Xs n ω
  let : IsProbabilityMeasure ν := hv.probability _
  let G (w) := exp (-(β * Lx x w))
  have ha : ∀ᵐ w ∂μ, w ∈ B.W :=
    ae_iff.mpr (withDensity_absolutelyContinuous _ _
      (ae_iff.mp (ae_restrict_mem B.standing.compact.measurableSet)))
  have hb : ∀ᵐ w ∂ν, G w ∈ Icc (exp (-(|β| * H x))) (exp (|β| * H x)) := by
    unfold ν
    rw [B.tilt Xs (n, ω)]
    refine ae_expMeasure_of_ae ?_
    filter_upwards [hx, ha] with w hw hw'
    have hm : K w ≤ |M| := (le_abs_self _).trans ((hM w hw').trans (le_abs_self M))
    have hl : |Lx x w| ≤ U x + |M| := by
      apply le_of_sq_le_sq _ (by have := hu x; positivity)
      rw [sq_abs]
      linarith only [hw, mul_le_mul_of_nonneg_left hm (hu x).le,
        mul_nonneg (hu x).le (abs_nonneg M), sq_nonneg (U x), sq_nonneg |M|]
    simp only [Set.mem_Icc, G, exp_le_exp, ← abs_le, abs_neg, abs_mul]
    exact mul_le_mul_of_nonneg_left hl (abs_nonneg _)
  have hg : Integrable G ν := hv.posterior_integrable _
    (continuous_exp.comp_continuousOn (continuousOn_const.mul hc).neg)
  have hl := integral_mono_ae (integrable_const _) hg (hb.mono fun _ h => h.1)
  have hr := integral_mono_ae hg (integrable_const _) (hb.mono fun _ h => h.2)
  simp only [integral_const, probReal_univ, one_smul] at hl hr
  have hp := (exp_pos _).trans_le hl
  exact ⟨hp, abs_le.mpr ⟨(le_log_iff_exp_le hp).mpr hl, (log_le_iff_le_exp hp).mpr hr⟩⟩

theorem prediction_domination (Xs : ℕ → Ω → X) (β : ℝ) :
    ∃ H : X → ℝ, Integrable H q ∧ ∀ᵐ x ∂q, ∀ n ω, B.Valid Xs (n, ω) →
      0 < B.prediction β Xs n ω x ∧ |log (B.prediction β Xs n ω x)| ≤ H x := by
  obtain ⟨H, hH, -, h⟩ := B.prediction_domination_uniform Xs
  exact ⟨fun x => |β| * H x, hH.const_mul _, h.mono fun _ hx n ω hv => hx n ω hv β⟩

section Mean

variable [m : MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

omit [IsProbabilityMeasure P] in
theorem prediction_integrable (hiid : IsIIDSample q Xs P) (β : ℝ) (i : ℕ) :
    Integrable (fun ω => log (B.prediction β Xs i ω (Xs i ω))) P := by
  obtain ⟨H,hH,h⟩ := B.prediction_domination Xs β
  have hm := B.prediction_measurable hiid i (b := fun _ => β) measurable_const
  have hd : Measurable[m, past hiid i] (id : Ω → Ω) :=
    measurable_id.mono le_rfl ((past hiid).le i)
  have he := (hm.comp (hd.prodMk (hiid.measurePreserving i).measurable)).log
  refine ((hiid.measurePreserving i).integrable_comp_of_integrable hH).mono'
    he.aestronglyMeasurable ?_
  filter_upwards [(hiid.measurePreserving i).quasiMeasurePreserving.ae h,
    B.ae_valid hiid] with ω hω hv
  exact (hω _ _ (hv i)).2

theorem conditional_prediction (hiid : IsIIDSample q Xs P) (β : ℝ) (i : ℕ) :
    B.predictiveLoss β Xs i =ᵐ[P]
      -P[fun ω => log (B.prediction β Xs i ω (Xs i ω)) | past hiid i] := by
  have he := fresh_mean hiid i (f := fun ω x => log (B.prediction β Xs i ω x))
    (B.prediction_measurable hiid i (b := fun _ => β) measurable_const).log
    (B.prediction_integrable hiid β i)
  exact he.symm.neg

theorem loss_integrable (hiid : IsIIDSample q Xs P) (β : ℝ) (i : ℕ) :
    Integrable (B.predictiveLoss β Xs i) P :=
  integrable_condExp.neg.congr (B.conditional_prediction hiid β i).symm

/-- Exact mean cost. No integrability of the reference log density is
required because the relative scores telescope before taking means. -/
theorem predictive_mean (hiid : IsIIDSample q Xs P) (β : ℝ) (n : ℕ) :
    (∑ i ∈ Finset.range n, ∫ ω, B.predictiveLoss β Xs i ω ∂P) =
      B.penalty n + log B.mass + ∫ ω, B.residual β Xs (n, ω) ∂P := by
  let Y (i : ℕ) (ω : Ω) := log (B.prediction β Xs i ω (Xs i ω))
  have hi (i : ℕ) : Integrable (Y i) P := B.prediction_integrable hiid β i
  have he (i : ℕ) : (∫ ω, B.predictiveLoss β Xs i ω ∂P) = -∫ ω, Y i ω ∂P := by
    rw [integral_congr_ae (B.conditional_prediction hiid β i), integral_neg',
      integral_condExp ((past hiid).le _)]
  have hh : (fun ω => B.residual β Xs (n, ω)) =ᵐ[P]
      fun ω => -(∑ i ∈ Finset.range n, Y i ω) - (B.penalty n + log B.mass) := by
    filter_upwards [B.ae_valid hiid] with ω hv
    have hr := B.revision_identity hv (fun _ _ => β) n
    simp only [revision, sub_self, Finset.sum_const_zero, sub_zero, (hv n).log_relative] at hr
    unfold Y
    linarith
  have hs : Integrable (fun ω => -(∑ i ∈ Finset.range n, Y i ω)) P :=
    (integrable_finsetSum _ (fun i _ => hi i)).neg
  rw [integral_congr_ae hh, integral_sub hs (integrable_const _), integral_neg, integral_const,
    probReal_univ, one_smul, integral_finsetSum _ (fun i _ => hi i)]
  simp only [he, Finset.sum_neg_distrib]
  ring

/-- Mean prequential loss through the constant term. The coefficient
of log log n is exactly 1−m, including when m exceeds one. -/
theorem predictive_expansion (hiid : IsIIDSample q Xs P) (hβ : 0 < β) :
    ∃ c : ℝ, Tendsto (fun n =>
      (∑ i ∈ Finset.range n, ∫ ω, B.predictiveLoss β Xs i ω ∂P) -
        (B.lam * log n - ((B.m:ℝ) - 1) * log (log n))) atTop (𝓝 c) := by
  obtain ⟨A⟩ := B.has_atlas
  obtain ⟨Q, hQ, ⟨E⟩⟩ := A.L.exists_empiricalProcessLimit_chart
    (fun i => (hiid.measurePreserving i).measurable)
    (fun i => (hiid.measurePreserving i).map_eq) hiid.indep
  have ht := (A.mean_residual hiid E hβ (b := fun _ => β)
    (fun n => aemeasurable_const) tendsto_const_nhds hβ hβ
    (Eventually.of_forall fun _ => .of_forall fun _ => ⟨le_rfl,le_rfl⟩)).2
  refine ⟨_, (ht.const_add (log B.mass)).congr fun n => ?_⟩
  rw [B.predictive_mean hiid, penalty]
  ring

end Mean

section Switching

variable {l u : ℝ}

/-- Variation of inverse temperature through the n-th revision. -/
def variation (b : ℕ → Ω → ℝ) (n : ℕ) (ω : Ω) :=
  ∑ i ∈ Finset.range n, |b (i+1) ω - b i ω|

omit [IsProbabilityMeasure q] in
private theorem training_bound {x : ℕ × Ω} (hv : B.Valid Xs x)
    (hl : 0 < l) {R : ℝ} (hr : ∀ a ∈ Icc (l / 2) (2 * u), |B.residual a Xs x| ≤ R)
    (hβ : β ∈ Icc l u) : |B.training Xs x β| ≤ 4 * R / l := by
  have hb := hl.trans_le hβ.1
  have h₁ := hv.tangent β (β/2)
  have h₂ := hv.tangent β (2*β)
  rw [Real.log_div (hv.positive _).ne' (hv.positive _).ne', hv.log_relative,
    hv.log_relative] at h₁ h₂
  have ha := abs_le.mp (hr β ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
  have hc := abs_le.mp (hr (β/2)
    ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
  have hd := abs_le.mp (hr (2*β) ⟨by linarith [hβ.1], by linarith [hβ.2]⟩)
  rw [le_div_iff₀ hl]
  apply (mul_le_mul_of_nonneg_left hβ.1 (abs_nonneg _)).trans
  rw [← abs_of_pos hb, ← abs_mul, abs_of_pos hb, abs_le]
  constructor <;> linarith

omit [IsProbabilityMeasure q] in
private theorem log_bound {x : ℕ × Ω} (hv : B.Valid Xs x)
    (hl : 0 < l) {R γ : ℝ} (hr : ∀ a ∈ Icc (l / 2) (2 * u), |B.residual a Xs x| ≤ R)
    (hβ : β ∈ Icc l u) (hγ : γ ∈ Icc l u) :
    |log (B.relative γ Xs x) - log (B.relative β Xs x)| ≤ 4 * R / l * |γ - β| := by
  have h₁ := hv.tangent β γ
  have h₂ := hv.tangent γ β
  rw [Real.log_div (hv.positive _).ne' (hv.positive _).ne'] at h₁ h₂
  have h (a) (ha : a ∈ Icc l u) :
      |B.training Xs x a * (γ-β)| ≤ 4 * R / l * |γ - β| := by
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_right (B.training_bound hv hl hr ha) (abs_nonneg _)
  exact abs_le.mpr ⟨by linarith [(abs_le.mp (h β hβ)).2],
    by linarith [(abs_le.mp (h γ hγ)).1]⟩

/-- A uniform bound on a sum of revisions uses only the total
variation, so it also applies to a small number of large switches. -/
private theorem small_changes {g r : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c) (hr : ∀ i, 0 ≤ r i)
    (h : ∀ᶠ i in atTop, |g i| ≤ c * log (log (↑(i + 1) : ℝ)) * r i)
    (ht : Tendsto (fun n : ℕ => log (log n) * (∑ i ∈ Finset.range n, r i) / log n)
      atTop (𝓝 0)) :
    Tendsto (fun n => (∑ i ∈ Finset.range n, g i) / log n) atTop (𝓝 0) := by
  obtain ⟨N, hN⟩ := eventually_atTop.1
    (h.and (eventually_ge_atTop 1))
  have hz := (tendsto_const_nhds (x := |∑ i ∈ Finset.range N, g i|)).div_atTop Profile.log_top
  have hh := hz.add (ht.const_mul c)
  rw [mul_zero, add_zero] at hh
  refine squeeze_zero_norm' ?_ hh
  filter_upwards [eventually_ge_atTop N, (tendsto_log_atTop.comp
    Profile.log_top).eventually_ge_atTop 0] with n hn hp
  change 0 ≤ log (log n) at hp
  rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (log_natCast_nonneg _),
    ← mul_div_assoc, ← add_div, ← Finset.sum_range_add_sum_Ico g hn]
  apply div_le_div_of_nonneg_right _ (log_natCast_nonneg _)
  apply (abs_add_le _ _).trans
  rw [← mul_assoc c, Finset.mul_sum]
  apply add_le_add_right
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  have hsub : Finset.Ico N n ⊆ Finset.range n := fun _ h =>
    Finset.mem_range.mpr (Finset.mem_Ico.mp h).2
  refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg hsub
    (fun i _ _ => mul_nonneg (mul_nonneg hc hp) (hr i)))
  refine Finset.sum_le_sum fun i hi => ?_
  obtain ⟨h₁,h₂⟩ := Finset.mem_Ico.mp hi
  obtain ⟨h₃,h₄⟩ := hN i h₁
  rw [Nat.cast_add, Nat.cast_one] at h₃
  apply h₃.trans
  have hi₀ : (1:ℝ) ≤ i := by exact_mod_cast h₄
  have hi : 0 < log ((i:ℝ)+1) := log_pos (by linarith)
  have hi' : (i:ℝ) + 1 ≤ n := by exact_mod_cast h₂
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (log_le_log hi (log_le_log (by positivity) hi')) hc) (hr i)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {b : ℕ → Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem revision_sublog (hiid : IsIIDSample q Xs P) (hl : 0 < l) (hu : 0 < u)
    (hb : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, b n ω ∈ Icc l u)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => log (log n) * variation b n ω / log n)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ Finset.range n, B.revision Xs b i ω) /
      log n) atTop (𝓝 0) := by
  obtain ⟨C,hC,h⟩ := B.residual_lil hiid (half_pos hl) (mul_pos two_pos hu)
  filter_upwards [h,hb,ht,B.ae_valid hiid] with ω hr hw hω hv
  refine small_changes (c := 4*C/l) (by positivity)
    (fun i => abs_nonneg (b (i+1) ω - b i ω)) ?_ hω
  filter_upwards [hw, (tendsto_add_atTop_nat 1).eventually (hr.and hw)] with n hn hh
  have he := B.log_bound (hv (n+1)) hl hh.1 hn hh.2
  unfold revision
  exact he.trans_eq (by ring)

omit [IsProbabilityMeasure P] in
theorem relative_compact (hiid : IsIIDSample q Xs P) (hl : 0 < l) (hu : 0 < u)
    (hb : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, b n ω ∈ Icc l u) :
    ∀ᵐ ω ∂P, Tendsto (fun n => -log (B.relative (b n ω) Xs (n, ω)) /
      log n) atTop (𝓝 B.lam) := by
  obtain ⟨C,_,hC⟩ := B.residual_lil hiid hl hu
  filter_upwards [hC,hb,B.ae_valid hiid] with ω hc hw hv
  have ht : Tendsto (fun n => B.residual (b n ω) Xs (n, ω) / log n) atTop (𝓝 0) := by
    have h := Profile.logLog_div_log.const_mul C
    rw [mul_zero] at h
    refine squeeze_zero_norm' ?_ h
    filter_upwards [hc,hw] with n hr hn
    rw [Real.norm_eq_abs, abs_div, abs_of_nonneg (log_natCast_nonneg _), ← mul_div_assoc]
    exact div_le_div_of_nonneg_right (hr _ hn) (log_natCast_nonneg _)
  have he := ((tendsto_const_nhds (x := B.lam)).sub
    (Profile.logLog_div_log.const_mul ((B.m : ℝ) - 1))).add ht
  simp only [mul_zero, sub_zero, add_zero] at he
  refine he.congr' ?_
  filter_upwards [Profile.log_top.eventually_gt_atTop 0] with n hn
  rw [(hv _).log_relative, neg_neg, penalty]
  dsimp
  field_simp

/-- A predictable power may keep switching within a positive compact
interval. Total variation o(log n / log log n) suffices to preserve the
learning coefficient in cumulative one-step loss. -/
theorem predictive_switching (hiid : IsIIDSample q Xs P) (hl : 0 < l) (hu : 0 < u)
    (hm : ∀ n, Measurable[past hiid n] (b n))
    (hb : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, b n ω ∈ Icc l u)
    (ht : ∀ᵐ ω ∂P, Tendsto (fun n : ℕ => log (log n) * variation b n ω / log n)
      atTop (𝓝 0)) :
    ∀ᵐ ω ∂P, Tendsto (fun n =>
      (∑ i ∈ Finset.range n, B.predictiveLoss (b i ω) Xs i ω) / log n) atTop (𝓝 B.lam) := by
  have hp : Policy hiid b := by
    refine ⟨hm, ⟨u,hu,hb.mono fun _ h => h.mono fun _ ha => ha.2⟩, ?_⟩
    filter_upwards [hb] with ω hw
    exact tendsto_atTop_mono' atTop
      (hw.mono fun _ h => mul_le_mul_of_nonneg_left h.1 (Nat.cast_nonneg _))
      (tendsto_natCast_atTop_atTop.atTop_mul_const hl)
  filter_upwards [B.revision_sublog hiid hl hu hb ht, B.relative_compact hiid hl hu hb,
    B.accounting hiid hp] with ω hr he ha
  have h := ((ha.add he).add hr).add
    ((tendsto_const_nhds (x := log B.mass)).div_atTop Profile.log_top)
  simp only [zero_add, add_zero] at h
  refine h.congr fun n => ?_
  simp only [add_div, sub_div, neg_div]
  ring

omit [IsProbabilityMeasure P] in
theorem relative_rate (hiid : IsIIDSample q Xs P) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => -log (B.relative β Xs (n, ω)) / log n)
      atTop (𝓝 B.lam) :=
  B.relative_compact (b := fun _ _ => β) hiid hβ hβ
    (.of_forall fun _ => Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩)

theorem predictive_rate (hiid : IsIIDSample q Xs P) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ Finset.range n, B.predictiveLoss β Xs i ω) /
      log n) atTop (𝓝 B.lam) := by
  refine B.predictive_switching (b := fun _ _ => β) hiid hβ hβ (fun _ => measurable_const)
    (.of_forall fun _ => Eventually.of_forall fun _ => ⟨le_rfl, le_rfl⟩) ?_
  exact .of_forall fun _ => by simp [variation]

/-- Cumulative Wat09 Bayes generalization error on one observation
stream. This is relative to the local optimum and needs neither a
realizable truth nor a one-step normalization or loss bound. -/
theorem cumulative_bayes (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, Tendsto (fun n => (∑ i ∈ Finset.range n,
      bayesGeneralizationError q B.p B.w₀ B.W B.φ 1 Xs i ω) / log n) atTop (𝓝 B.lam) := by
  rw [← B.predictiveLoss_one]
  exact B.predictive_rate hiid one_pos

end Switching

end Rati.SLT.Phase.Basin
