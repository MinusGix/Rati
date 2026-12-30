/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Phase.Concentration
import RatiSLT.Phase.Exchangeability
import RatiSLT.Uniform

/-!
# Pathwise free-energy control for finite observation spaces

The parameter space can have arbitrary dimension and singularities.
For a finite observation alphabet the standardized count errors control
the *entire* empirical process via relative finite variance. Combining
this with the local volume laws gives a simultaneous estimate over every
sample size, with an explicit price for random fluctuation. The same
random variable controls all basins and all admissible changes of prior.

This estimate supplies the upper half of the disclosure phase boundary.
Strict power separation works for every positive inverse temperature.
At the critical power, a quantitative exponential moment condition
preserves the logarithmic test without sacrificing any power.
-/

noncomputable section

namespace Rati.SLT.Phase

open MeasureTheory Filter Topology Real ProbabilityTheory Set SingularLearningTheory
open scoped ENNReal NNReal

variable {X Ω I : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {β : ℝ}

namespace Frequencies

/-- Twice a centered indicator has sub-Gaussian variance proxy one. -/
def centered (q : Measure X) (x y : X) : ℝ :=
  ({x} : Set X).indicator (fun _ => (2 : ℝ)) y - q.real {x} * 2

variable [Fintype X] [Nonempty X] [MeasurableSingletonClass X]

/-- Shared noise for every basin on a given sample stream. -/
def countError (q : Measure X) (Xs : ℕ → Ω → X) :=
  maxSquare (fun x i => centered q x ∘ Xs i)

/-- Null letters, including outcomes predicted only by a misspecified
model, contribute zero. -/
def weight (q : Measure X) := ∑ x : X, (q.real {x})⁻¹

omit [Nonempty X] [MeasurableSingletonClass X] [IsProbabilityMeasure q] in
theorem weight_nonneg (q : Measure X) : 0 ≤ weight q :=
  Finset.sum_nonneg fun _ _ => inv_nonneg.mpr measureReal_nonneg

omit [IsProbabilityMeasure q] in
theorem noise (hiid : IsIIDSample q Xs P) : Noise P (countError q Xs) := by
  refine maxSquare_noise _ (fun x => hiid.indep.comp (fun _ => centered q x)
    (fun _ => measurable_of_countable _))
    (fun x n => (measurable_of_countable _).comp (hiid.measurePreserving n).measurable) ?_
  intro x n
  let f := ({x} : Set X).indicator (fun _ => (2:ℝ))
  have hm : Measurable f := measurable_const.indicator (measurableSet_singleton _)
  have he : ∫ ω, f (Xs n ω) ∂P = q.real {x} * 2 := by
    rw [← integral_map (hiid.measurePreserving n).measurable.aemeasurable
      hm.aestronglyMeasurable, (hiid.measurePreserving n).map_eq]
    exact integral_indicator_const _ (measurableSet_singleton _)
  have hr := hasSubgaussianMGF_of_mem_Icc (μ := P)
    (hm.comp (hiid.measurePreserving n).measurable).aemeasurable (a := 0) (b := 2)
    (Eventually.of_forall fun ω => by
      classical
      simp only [Function.comp_apply, f, indicator_apply, mem_Icc]
      split <;> norm_num)
  simp only [Function.comp_apply, he] at hr
  norm_num at hr
  exact hr

omit [Nonempty X] in
private theorem centered_sum (q : Measure X) [IsProbabilityMeasure q]
    (f : X → ℝ) (y : X) :
    ∑ x, centered q x y * f x = 2 * (f y - ∫ x, f x ∂q) := by
  classical
  rw [integral_fintype Integrable.of_finite]
  simp only [centered, sub_mul, Finset.sum_sub_distrib, indicator_apply, mem_singleton_iff,
    ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ite_true, smul_eq_mul, mul_sub]
  congr 1
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => by ring

omit [MeasurableSpace Ω] [Nonempty X] in
private theorem error_eq (q : Measure X) [IsProbabilityMeasure q] (Xs : ℕ → Ω → X)
    (f : X → ℝ) (n : ℕ) (ω : Ω) :
    ∑ x, PartialSums.total (fun i => centered q x ∘ Xs i) n ω * f x =
      2 * ((∑ i ∈ Finset.range n, f (Xs i ω)) - n * ∫ x, f x ∂q) := by
  simp only [PartialSums.total, Function.comp_apply, Finset.sum_mul]
  rw [Finset.sum_comm]
  simp only [centered_sum, ← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const,
    Finset.card_range, nsmul_eq_mul]

private theorem letter_bound {n : ℕ} {p z f D : ℝ} (hp : 0 ≤ p) (hz : p = 0 → z = 0)
    (hn : 0 < (n : ℝ)) (hd : z ^ 2 / n ≤ D) {V : ℝ} (hv : 0 < V) :
    |z * f| ≤ n / V * (p * f ^ 2) + V / 4 * D * p⁻¹ := by
  rcases eq_or_lt_of_le hp with rfl | hp
  · simp [hz rfl]
  have hb := (div_le_iff₀ hn).mp hd
  rw [abs_mul, ← div_eq_mul_inv]
  field_simp
  have hs := sq_nonneg (2 * (n : ℝ) * p * |f| - V * |z|)
  rw [sub_sq, mul_pow, mul_pow V, sq_abs, sq_abs] at hs
  apply (mul_le_mul_iff_right₀ hn).mp
  linarith [mul_le_mul_of_nonneg_right hb (sq_nonneg V)]

omit [IsProbabilityMeasure P] in
/-- A single event controls the empirical integrals of *every* function
on the alphabet. Relative finite variance will absorb half of the
extensive loss. -/
theorem simultaneous (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n → ∀ f : X → ℝ, ∀ V : ℝ, 0 < V →
      |(∑ i ∈ Finset.range n, f (Xs i ω)) - n * ∫ x, f x ∂q| ≤
        n / (2 * V) * (∫ x, f x ^ 2 ∂q) + V * weight q / 8 * countError q Xs n ω := by
  have he : ∀ᵐ y ∂q, q.real {y} ≠ 0 :=
    ae_iff_of_countable.mpr fun y hy => fun h => hy ((measureReal_eq_zero_iff).mp h)
  filter_upwards [ae_all_iff.mpr fun i =>
    (hiid.measurePreserving i).quasiMeasurePreserving.ae he] with ω hω n hn f V hv
  let z (x) := PartialSums.total (fun i => centered q x ∘ Xs i) n ω
  let D := countError q Xs n ω
  have hz (x : X) (hx : q.real {x} = 0) : z x = 0 := by
    refine Finset.sum_eq_zero fun i _ => ?_
    have hne : Xs i ω ≠ x := fun he => (hω i) (by rw [he, hx])
    simp [centered, hne, hx]
  have hu (x : X) : z x ^ 2 / n ≤ D := Finset.le_sup'
    (fun x => z x ^ 2 / n) (Finset.mem_univ x)
  have hl := (Finset.abs_sum_le_sum_abs (fun x => z x * f x) Finset.univ).trans
    (Finset.sum_le_sum fun x _ => letter_bound measureReal_nonneg (hz x)
      (Nat.cast_pos.mpr hn) (hu x) hv)
  rw [show ∑ x, z x * f x = _ from error_eq q Xs f n ω, abs_mul,
    abs_of_pos (by norm_num : (0 : ℝ) < 2),
    Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum] at hl
  have hi : ∫ x, f x ^ 2 ∂q = ∑ x, q.real {x} * f x ^ 2 := integral_fintype Integrable.of_finite
  rw [hi, weight, show (n : ℝ) / (2 * V) = n / V / 2 by ring]
  change _ ≤ _ + _ * D
  linarith

end Frequencies

namespace Basin

open Frequencies

variable (B : Basin q)

/-- The numerical form of relative finite variance. Any positive upper
bound on the ratio of second moment to excess loss can be supplied. -/
structure MomentBound (B : Basin q) (V : ℝ) : Prop where
  pos : 0 < V
  bound : ∀ w ∈ B.W, ∫ x, logDensityRatio B.p B.w₀ x w ^ 2 ∂q ≤
    V * excessLoss q B.p B.w₀ w

omit [IsProbabilityMeasure q] in
theorem exists_momentBound : ∃ V, B.MomentBound V := by
  obtain ⟨c, hc, he⟩ := B.standing.rfv.exists_integral_sq_le_inv_mul
  exact ⟨_, inv_pos.mpr hc, he⟩

private def kernel (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) (w : Fin B.d → ℝ) :=
  exp (-(β * ∑ i ∈ Finset.range n, logDensityRatio B.p B.w₀ (Xs i ω) w))

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
private theorem kernel_measurable (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    Measurable (B.kernel β Xs n ω) := by
    have hm (i) : Measurable (fun w => logDensityRatio B.p B.w₀ (Xs i ω) w) :=
      (measurable_uncurry_logDensityRatio B.standing.measurable B.w₀).comp
        (measurable_const.prodMk measurable_id)
    have h := Finset.measurable_fun_sum (Finset.range n)
      (f := fun i w => logDensityRatio B.p B.w₀ (Xs i ω) w) fun i _ => hm i
    exact measurable_exp.comp (h.const_mul β).neg

omit [IsProbabilityMeasure P] [IsProbabilityMeasure q] in
private theorem evidence_kernel (hiid : IsIIDSample q Xs P) (β : ℝ) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n →
      evidence B.p B.W B.φ β Xs n ω = exp (-(β * (n * B.fit Xs (n, ω)))) *
        ∫ w in B.W, B.kernel β Xs n ω w ∂priorMeasure B.φ univ := by
  have hm := B.standing.compact.measurableSet
  have he := ae_all_iff.mpr fun i =>
    (hiid.measurePreserving i).quasiMeasurePreserving.ae B.standing.pos
  filter_upwards [he] with ω hw n hn
  rw [evidence, priorMeasure, Measure.restrict_univ, restrict_withDensity hm,
    integral_withDensity_eq_integral_toReal_smul₀
      (B.prior.continuousOn.aemeasurable hm).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun hm fun w h => ?_
  have hl (i : ℕ) : logDensityRatio B.p B.w₀ (Xs i ω) w =
      log (B.p B.w₀ (Xs i ω)) - log (B.p w (Xs i ω)) :=
    log_div (hw i _ B.standing.mem).ne' (hw i _ h).ne'
  simp only [kernel, hl, Finset.sum_sub_distrib, smul_eq_mul,
    ENNReal.toReal_ofReal (B.prior.nonneg h)]
  rw [mul_comm (B.φ w), ← mul_assoc, ← exp_add]
  congr 2
  simp only [fit, empiricalNegativeLogLikelihood]
  field_simp
  ring

omit [IsProbabilityMeasure q] in
theorem penalty_log {n : ℕ} (hn : 1 < (n : ℝ)) :
    B.penalty n = -log (laplaceScale B.lam B.m n) := by
  have hp := one_pos.trans hn
  rw [penalty, laplaceScale, log_mul (rpow_pos_of_pos hp _).ne'
    (rpow_pos_of_pos (log_pos hn) _).ne', log_rpow hp, log_rpow (log_pos hn)]
  ring

variable [Fintype X] [Nonempty X] [MeasurableSingletonClass X]

omit [Nonempty X] [Fintype X] in
private theorem excess_measurable [Finite X] : Measurable (excessLoss q B.p B.w₀) := by
  let := Fintype.ofFinite X
  have he (w) : excessLoss q B.p B.w₀ w =
      ∑ x, q.real {x} * logDensityRatio B.p B.w₀ x w := integral_fintype Integrable.of_finite
  simp_rw [funext he]
  refine Finset.measurable_fun_sum _ fun i _ => Measurable.const_mul ?_ _
  exact (measurable_uncurry_logDensityRatio B.standing.measurable B.w₀).comp
    (measurable_const.prodMk measurable_id)

/-- Numerical coefficient of the common fluctuation. -/
def sensitivity (q : Measure X) (β V : ℝ) := β * V * weight q / 8

variable {V : ℝ}

omit [IsProbabilityMeasure P] in
private theorem kernel_bounds (hiid : IsIIDSample q Xs P) (hβ : 0 < β) (hv : B.MomentBound V) :
    ∀ᵐ ω ∂P, ∀ n : ℕ, 0 < n →
      LikelihoodBounds B.W (excessLoss q B.p B.w₀) (B.kernel β Xs n ω)
        (β / 2) (3 * β / 2) (sensitivity q β V * countError q Xs n ω) n := by
  filter_upwards [simultaneous hiid] with ω hω n hn w hw
  have hp := hv.pos
  have he := hω n hn (fun x => logDensityRatio B.p B.w₀ x w) V hp
  have hi := mul_le_mul_of_nonneg_left (hv.bound w hw)
    (show (0:ℝ) ≤ n / (2*V) by positivity)
  rw [show (n : ℝ) / (2*V) * (V * excessLoss q B.p B.w₀ w) =
      n * excessLoss q B.p B.w₀ w / 2 by field_simp] at hi
  have hf := abs_le.mp (he.trans (add_le_add hi le_rfl))
  simp only [kernel, sensitivity, exp_le_exp]
  unfold excessLoss at *
  constructor <;> linarith [mul_le_mul_of_nonneg_left hf.1 hβ.le,
    mul_le_mul_of_nonneg_left hf.2 hβ.le]

end Basin

/-- A pathwise bound by a fixed constant plus a multiple of one shared
noise statistic, at all sufficiently large sample sizes. -/
def Controlled (P : Measure Ω) (D : ℕ → Ω → ℝ) (a : ℝ) (H : ℕ × Ω → ℝ) : Prop :=
  ∃ b : ℝ, ∀ᵐ ω ∂P, ∀ᶠ n in atTop, |H (n, ω)| ≤ b + a * D n ω

namespace Controlled

variable {D : ℕ → Ω → ℝ} {a b : ℝ} {H K : ℕ × Ω → ℝ}

omit [IsProbabilityMeasure P] in
theorem sub (h : Controlled P D a H) (g : Controlled P D b K) :
    Controlled P D (a + b) (fun x => H x - K x) := by
  obtain ⟨c, hc⟩ := h
  obtain ⟨d, hd⟩ := g
  refine ⟨c + d, ?_⟩
  filter_upwards [hc, hd] with ω hw hw'
  filter_upwards [hw, hw'] with n hn hn'
  exact (abs_sub _ _).trans ((add_le_add hn hn').trans_eq (by ring))

omit [IsProbabilityMeasure P] in
theorem congr (h : Controlled P D a H)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, H (n, ω) = K (n, ω)) :
    Controlled P D a K := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c, ?_⟩
  filter_upwards [hc, he] with ω hw hw'
  filter_upwards [hw, hw'] with n hn hn'
  rwa [← hn']

omit [IsProbabilityMeasure P] in
theorem add_const (h : Controlled P D a H) (v : ℝ) :
    Controlled P D a (fun x => H x + v) := by
  obtain ⟨c, hc⟩ := h
  refine ⟨c + |v|, ?_⟩
  filter_upwards [hc] with ω hw
  filter_upwards [hw] with n hn
  exact (abs_add_le _ _).trans ((add_le_add hn le_rfl).trans_eq (by ring))

omit [IsProbabilityMeasure P] in
/-- A common pathwise bound passes through a finite sum of evidences.
The realized minimizing index is allowed to change on every date. -/
theorem total [Fintype I] [Nonempty I] {s : I → Profile}
    {F : ℕ × Ω → I → ℝ} {A : ℕ × Ω → ℝ}
    (h : ∀ i, Controlled P D a (fun x => F x i - A x - (s i).score x.1))
    {i : I} (hi : Optimal s i) :
    Controlled P D a (fun x => totalEnergy (F x) - A x - (s i).score x.1) := by
  choose c hc using h
  obtain ⟨j, _, hj⟩ := Finset.exists_max_image Finset.univ c Finset.univ_nonempty
  have hd : ∀ᶠ n in atTop, ∀ k, (s i).score n ≤ (s k).score n := by
    refine eventually_all.mpr fun k => ?_
    rcases hi.eq_or_ahead k with he | he
    · simp [he]
    · exact (he.gap.eventually_ge_atTop 0).mono fun _ hn => sub_nonneg.mp hn
  refine ⟨c j + |log (Fintype.card I)|, ?_⟩
  filter_upwards [ae_all_iff.mpr hc] with ω hω
  filter_upwards [hd, eventually_all.mpr hω] with n hn hw
  obtain ⟨k, hk⟩ := exists_leader (F (n, ω))
  change ∀ i, |F (n, ω) i - A (n, ω) - (s i).score n| ≤ c i + a * D n ω at hw
  rw [abs_le]
  constructor
  · linarith [(abs_le.mp (hw k)).1, hk.bound, hn k, hj k (Finset.mem_univ _),
      le_abs_self (log (Fintype.card I))]
  · linarith [(abs_le.mp (hw i)).2, totalEnergy_le (F (n, ω)) i, hj i (Finset.mem_univ _),
      abs_nonneg (log (Fintype.card I))]

end Controlled

namespace Basin

open Frequencies

variable [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
  (B : Basin q) {V : ℝ}

omit [IsProbabilityMeasure q] [Nonempty X] [MeasurableSingletonClass X] in
theorem sensitivity_nonneg (hβ : 0 < β) (hv : 0 < V) :
    0 ≤ sensitivity q β V :=
  div_nonneg (mul_nonneg (mul_pos hβ hv).le (weight_nonneg _)) (by norm_num)

omit [IsProbabilityMeasure P] in
/-- Pathwise Watanabe remainder bound. The statistic depends on the
data alone. Neither its definition nor its tail constants depend on
the dimension, learning coefficient, multiplicity, or chosen prior. -/
theorem residual_control (hiid : IsIIDSample q Xs P) (hβ : 0 < β) (hv : B.MomentBound V) :
    Controlled P (countError q Xs) (sensitivity q β V) (B.residual β Xs) := by
  have hm := B.standing.compact.measurableSet
  have hf := priorMeasure_ne_top hm (B.prior.continuousOn.integrableOn_compact
    (μ := volume) B.standing.compact)
  obtain ⟨a, ha, b, hb, h⟩ := uniform_integral_bounds_explicit B.exponents hm hf
    B.excess_measurable B.standing.rfv.excessLoss_nonneg
    (show 0 < β / 2 by positivity) (show 0 < 3 * β / 2 by positivity)
  refine ⟨max (-log a) (log b), ?_⟩
  filter_upwards [B.evidence_kernel hiid β, B.kernel_bounds hiid hβ hv] with ω he hk
  filter_upwards [eventually_ge_atTop 2] with n hn
  have hn' : (2 : ℝ) ≤ n := by exact_mod_cast hn
  have hn₀ : 0 < n := by omega
  let D := sensitivity q β V * countError q Xs n ω
  have hu := h D D n hn' _ (B.kernel_measurable β Xs n ω) (hk n hn₀)
  have h₁ : 1 < (n : ℝ) := by linarith
  have hs := laplaceScale_pos (lam := B.lam) (theta := (B.m:ℝ)) h₁
  have hl := log_le_log (mul_pos (mul_pos (exp_pos _) ha) hs) hu.1
  have hp := (mul_pos (mul_pos (exp_pos _) ha) hs).trans_le hu.1
  have hr := log_le_log hp hu.2
  rw [log_mul (mul_pos (exp_pos _) ha).ne' hs.ne', log_mul (exp_pos _).ne' ha.ne',
    log_exp] at hl
  rw [log_mul (mul_pos (exp_pos _) hb).ne' hs.ne', log_mul (exp_pos _).ne' hb.ne',
    log_exp] at hr
  have hid := B.energy_eq β Xs (n, ω)
  rw [energy, freeEnergy, he n hn₀, log_mul (exp_pos _).ne' hp.ne', log_exp,
    B.penalty_log h₁] at hid
  change |B.residual β Xs (n, ω)| ≤ max (-log a) (log b) + D
  rw [abs_le]
  constructor <;> linarith [le_max_left (-log a) (log b), le_max_right (-log a) (log b)]

end Basin

/-- The surface on which convergence can depend on multiplicity. -/
def Profile.Critical (s t : Profile) : Prop :=
  s.linear = t.linear ∧ t.logCoeff - s.logCoeff = 1

private theorem slack {s t : Profile} (hp : ¬s.Pays t) (hc : ¬s.Critical t) :
    ∃ δ > (0 : ℝ), ¬ (Profile.mk s.linear (s.logCoeff + δ) s.logLogCoeff).Pays t := by
  unfold Profile.Pays Disclosure.Pays at hp ⊢
  unfold Profile.Critical at hc
  simp only [one_mul] at hp ⊢
  by_cases hl : s.linear = t.linear
  · have hg : 1 < t.logCoeff - s.logCoeff := by
      refine lt_of_le_of_ne (le_of_not_gt fun h => hp (.inr ⟨hl,.inl h⟩)) ?_
      exact fun he => hc ⟨hl,he.symm⟩
    refine ⟨(t.logCoeff - s.logCoeff - 1) / 2, by linarith, ?_⟩
    rintro (h | ⟨_, h | ⟨h,_⟩⟩) <;> linarith
  exact ⟨1, one_pos, fun h => hp (h.imp_right fun h' => (hl h'.1).elim)⟩

variable {D : ℕ → Ω → ℝ} {a : ℝ} {s t : Profile} {H : ℕ × Ω → ℝ}

theorem Noise.profile_summable (h : Noise P D) (ha : 0 ≤ a) (hp : ¬s.Pays t)
    (hc : s.Critical t → a < 1 / 2) :
    ∀ᵐ ω ∂P, Summable (fun n => exp (a * D n ω) * exp (s.score n - t.score n)) := by
  by_cases hs : s.Critical t
  · exact h.ae_summable ha (hc hs) (fun _ => (exp_pos _).le)
      (not_not.mp (mt (Profile.pays_iff _ _).mpr hp))
  obtain ⟨δ, hδ, hδ'⟩ := slack hp hs
  let ε := δ / (a + 1)
  have he : 0 < ε := by unfold ε; positivity
  have he' : a * ε ≤ δ := by
    unfold ε
    rw [← mul_div_assoc, div_le_iff₀ (by positivity : 0 < a + 1)]
    linarith
  have hm := not_not.mp (mt (Profile.pays_iff _ _).mpr hδ')
  filter_upwards [h.sublog ε he] with ω hw
  apply hm.of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hw, eventually_gt_atTop 1] with n hn hn'
  rw [← exp_add, Real.norm_eq_abs, abs_exp, exp_le_exp]
  dsimp only [Profile.score]
  have hl := (log_pos (by exact_mod_cast hn' : (1:ℝ) < n)).le
  linarith [mul_le_mul_of_nonneg_left hn ha, mul_le_mul_of_nonneg_right he' hl]

/-- Summable random odds. The extra numerical hypothesis is needed
here only at the critical power, where sublogarithmic errors alone
would lose the multiplicity comparison. -/
theorem Controlled.summable (h : Controlled P D a
    (fun x => H x - (s.score x.1 - t.score x.1))) (hd : Noise P D) (ha : 0 ≤ a)
    (hp : ¬s.Pays t) (hc : s.Critical t → a < 1 / 2) :
    ∀ᵐ ω ∂P, Summable (fun n => exp (H (n, ω))) := by
  obtain ⟨b, hb⟩ := h
  filter_upwards [hb, hd.profile_summable ha hp hc] with ω hw hs
  apply (hs.mul_left (exp b)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [hw] with n hn
  rw [Real.norm_eq_abs, abs_exp, ← exp_add, ← exp_add, exp_le_exp]
  linarith [(abs_le.mp hn).2]

open Disclosure

/-- Complete market dichotomy for any queried posterior mass. The
upper bound is required only at one optimal denominator component,
and only on the potentially summable side of the test. -/
theorem Expansion.market {s : I → Profile} [Fintype I] [Nonempty I] {i j : I}
    {F : ℕ × Ω → I → ℝ} {A : ℕ × Ω → ℝ} (h : Expansion P F s A)
    (hj : Optimal s j) (hd : Noise P D) (ha : 0 ≤ a)
    (hu : Controlled P D a (fun x =>
      (F x j - F x i) - ((s j).score x.1 - (s i).score x.1)))
    (hc : ¬ (s j).Pays (s i) → (s j).Critical (s i) → a < 1 / 2) :
    ∀ᵐ ω ∂P, Boundary (fun n => posterior (F (n, ω)) i) ((s j).Pays (s i)) := by
  by_cases hp : (s j).Pays (s i)
  · exact h.boundary hj (fun he => (he hp).elim)
  filter_upwards [hu.summable (H := fun x => F x j - F x i) hd ha hp (hc hp)] with ω hw
  have hn (n) := (posterior_pos (F (n, ω)) i).le
  have hs := hw.of_nonneg_of_le hn fun n => posterior_le_odds _ _ _
  exact (boundary_iff hn).mpr (by simp [hs, hp])

/-- The two competitions may have distinct index sets, dimensions and
winners. Any nonnegative discount agreeing eventually with their evidence
ratio inherits the same market test, provided the critical moment is available. -/
theorem Expansion.ratio_boundary {J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
    {s : I → Profile} {t : J → Profile} {i : I} {j : J} {A : ℕ × Ω → ℝ}
    {F : ℕ × Ω → I → ℝ} {G : ℕ × Ω → J → ℝ} {Y : ℕ → Ω → ℝ} {b : ℝ}
    (h : Expansion P F s A) (g : Expansion P G t A) (hi : Optimal s i) (hj : Optimal t j)
    (hd : Noise P D) (ha : 0 ≤ a + b)
    (hu : ∀ k, Controlled P D a (fun x => F x k - A x - (s k).score x.1))
    (hv : ∀ k, Controlled P D b (fun x => G x k - A x - (t k).score x.1))
    (hc : ¬ (s i).Pays (t j) → (s i).Critical (t j) → a + b < 1 / 2)
    (hn : ∀ᵐ ω ∂P, ∀ n, 0 ≤ Y n ω)
    (he : ∀ᵐ ω ∂P, ∀ᶠ n in atTop, Y n ω = evidenceRatio (F (n, ω)) (G (n, ω))) :
    ∀ᵐ ω ∂P, Boundary (fun n => Y n ω) ((s i).Pays (t j)) := by
  by_cases hp : (s i).Pays (t j)
  · have hw := (h.paired g).buy_settled fun k l hk hl _ => by
      rw [hk.eq_of_optimal hi, hl.eq_of_optimal hj]
      exact hp
    filter_upwards [hn, he, hw] with ω hn' he' hw'
    refine (boundary_iff hn').mpr ⟨fun _ => hp, fun _ hs => ?_⟩
    exact (settled_iff (fun _ => (exp_pos _).le)).mp ⟨_, hw'⟩ ((summable_congr_atTop he').mp hs)
  have hh := (Controlled.total hu hi).sub (Controlled.total hv hj)
  have hr : Controlled P D (a + b) (fun x => totalEnergy (F x) - totalEnergy (G x) -
      ((s i).score x.1 - (t j).score x.1)) :=
    hh.congr (ae_of_all _ fun _ => Eventually.of_forall fun _ => by ring)
  have hs := hr.summable (H := fun x => totalEnergy (F x) - totalEnergy (G x))
    hd ha hp (hc hp)
  filter_upwards [hn, he, hs] with ω hn' he' hs'
  have hy := (summable_congr_atTop he').mpr hs'
  exact (boundary_iff hn').mpr (by simp [hy, hp])

namespace Basin

variable {J : Type*} [Fintype I] [Nonempty I] [Fintype J] [Nonempty J]
  {F : ℕ × Ω → I → ℝ} {G : ℕ × Ω → J → ℝ}

omit [IsProbabilityMeasure P] in
/-- For the upper bound a numerator component may use *any*
denominator component. The two families need not have the same
indices. Nonleading numerator components must also be accounted for. -/
theorem summable_ratio
    (h : ∀ j, ∃ i, ∀ᵐ ω ∂P, Summable (fun n => exp (F (n, ω) i - G (n, ω) j))) :
    ∀ᵐ ω ∂P, Summable (fun n => evidenceRatio (F (n, ω)) (G (n, ω))) := by
  choose k hk using h
  filter_upwards [ae_all_iff.mpr hk] with ω hw
  have hs : Summable (fun n => ∑ j, exp (F (n, ω) (k j) - G (n, ω) j)) :=
    summable_sum fun j _ => hw j
  refine hs.of_nonneg_of_le (fun _ => (exp_pos _).le) fun n => ?_
  rw [evidenceRatio_eq, Finset.sum_div]
  refine Finset.sum_le_sum fun j _ => ?_
  rw [show F (n, ω) (k j) - G (n, ω) j = -G (n, ω) j - -F (n, ω) (k j) by ring,
    exp_sub]
  exact div_le_div_of_nonneg_left (exp_pos _).le (exp_pos _)
    (Finset.single_le_sum (f := fun i => exp (-F (n, ω) i)) (fun _ _ => (exp_pos _).le)
      (Finset.mem_univ (k j)))


omit [IsProbabilityMeasure q] [Nonempty I] in
/-- A minimum-loss reference represented by a vertex has at least one
visible basin, even if several components share its optimal triple. -/
theorem visible_representative (D : I → Basin q)
    (hv : ∀ j, (∀ i, (D j).loss ≤ (D i).loss) → Vertex D j)
    (j : I) (hj : ∀ i, (D j).loss ≤ (D i).loss) :
    ∃ i, Visible D i ∧ (D i).reference =ᵐ[q] (D j).reference := by
  let K := {i // (D i).reference =ᵐ[q] (D j).reference}
  have : Nonempty K := ⟨⟨j, EventuallyEq.rfl⟩⟩
  obtain ⟨k, hk⟩ := exists_optimal fun k : K => (D k).profile 1
  have hkj := (D k).loss_eq_of_reference (D j) k.property
  have hl (i : I) : (D k).loss ≤ (D i).loss := hkj.le.trans (hj i)
  refine ⟨k, ⟨fun i he => ?_, hv _ hl⟩, k.property⟩
  rcases he with he | ⟨he, hr, h⟩
  · exact (hl i).not_gt he
  exact hk ⟨i, hr.trans k.property⟩ ((Profile.basin_ahead_iff one_pos).mpr (.inr ⟨he,h⟩))

variable [Fintype X] [Nonempty X] [MeasurableSingletonClass X]
  (B C : Basin q) {U V : ℝ}

omit [Fintype X] in
/-- Strong law for the free energy per sample, including the random
term at the optimal reference. -/
theorem energy_ae_div [Finite X] (hiid : IsIIDSample q Xs P) (hβ : 0 < β) :
    ∀ᵐ ω ∂P, Tendsto (fun n => B.energy β Xs (n, ω) / (n : ℝ)) atTop (𝓝 (β * B.loss)) := by
  let := Fintype.ofFinite X
  obtain ⟨V, hv⟩ := B.exists_momentBound
  obtain ⟨b, hb⟩ := B.residual_control hiid hβ hv
  have ht : Tendsto (fun n : ℕ => log n / n) atTop (𝓝 0) :=
    Profile.log_div.comp tendsto_natCast_atTop_atTop
  let a := sensitivity q β V
  have ha : 0 ≤ a := sensitivity_nonneg hβ hv.pos
  filter_upwards [B.fit_ae_tendsto hiid Integrable.of_finite,
    hb, (Frequencies.noise hiid).sublog _ one_pos] with ω hf hw hd
  have he : Tendsto (fun n => B.residual β Xs (n, ω) / (n : ℝ)) atTop (𝓝 0) := by
    refine squeeze_zero_norm' ?_ (show Tendsto
      (fun n : ℕ => b / n + a * (log n / n)) atTop (𝓝 0) by
        simpa using (tendsto_const_nhds (x := b) |>.div_atTop
          tendsto_natCast_atTop_atTop).add (ht.const_mul a))
    filter_upwards [hw, hd] with n hn hn'
    rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, ← mul_div_assoc, ← add_div]
    rw [one_mul] at hn'
    exact div_le_div_of_nonneg_right (hn.trans
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hn' ha))) (Nat.cast_nonneg _)
  have hpen : Tendsto (fun n => B.penalty n / (n : ℝ)) atTop (𝓝 0) :=
    Profile.penalty_div ..
  have h := ((hf.const_mul β).add hpen).add he
  rw [add_zero, add_zero] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 0] with n hn
  rw [B.energy_eq, add_div, add_div]
  dsimp only
  field_simp

omit [Fintype X] in
/-- Loss separation alone makes empirical odds almost surely summable. -/
theorem summable_of_loss [Finite X] (hiid : IsIIDSample q Xs P) (hβ : 0 < β)
    (hl : B.loss < C.loss) :
    ∀ᵐ ω ∂P, Summable (fun n => exp (B.energy β Xs (n, ω) - C.energy β Xs (n, ω))) := by
  let a := (β * B.loss - β * C.loss) / 2
  have ha : a < 0 := by unfold a; linarith [mul_lt_mul_of_pos_left hl hβ]
  filter_upwards [B.energy_ae_div hiid hβ, C.energy_ae_div hiid hβ] with ω hb hc
  apply (summable_geometric_of_lt_one (exp_pos a).le
    (exp_lt_one_iff.mpr ha)).of_norm_bounded_eventually
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [eventually_gt_atTop 0, (hb.sub hc).eventually (gt_mem_nhds
    (show β * B.loss - β * C.loss < a by unfold a; linarith [mul_lt_mul_of_pos_left hl hβ]))]
    with n hn h
  rw [Real.norm_eq_abs, abs_exp, ← exp_nat_mul, exp_le_exp, mul_comm]
  simp only [← sub_div] at h
  exact ((div_lt_iff₀ (by positivity : 0 < (n : ℝ))).mp h).le

omit [IsProbabilityMeasure P] in
theorem gap_control (hiid : IsIIDSample q Xs P) (hβ : 0 < β)
    (hu : B.MomentBound U) (hv : C.MomentBound V) (he : B.reference =ᵐ[q] C.reference) :
    Controlled P (Frequencies.countError q Xs) (sensitivity q β U + sensitivity q β V)
      (fun x => (B.energy β Xs x - C.energy β Xs x) -
        ((B.profile β).score x.1 - (C.profile β).score x.1)) := by
  refine ((B.residual_control hiid hβ hu).sub (C.residual_control hiid hβ hv)).congr ?_
  filter_upwards [B.noise_eq C hiid he β] with ω hw
  filter_upwards with n
  dsimp only [residual]
  rw [hw n]
  ring

/-- The upper test for basins at the same reference. Away from a unit
RLCT difference there is no temperature restriction. -/
theorem summable_of_reference (hiid : IsIIDSample q Xs P) (hβ : 0 < β)
    (hu : B.MomentBound U) (hv : C.MomentBound V) (he : B.reference =ᵐ[q] C.reference)
    (hp : ¬ Disclosure.Pays 1 B.lam B.m C.lam C.m)
    (hc : C.lam - B.lam = 1 → sensitivity q β U + sensitivity q β V < 1 / 2) :
    ∀ᵐ ω ∂P, Summable (fun n => exp (B.energy β Xs (n, ω) - C.energy β Xs (n, ω))) := by
  refine (B.gap_control C hiid hβ hu hv he).summable
    (H := fun x => B.energy β Xs x - C.energy β Xs x) (Frequencies.noise hiid)
    (add_nonneg (sensitivity_nonneg hβ hu.pos) (sensitivity_nonneg hβ hv.pos))
    ?_ (fun h => hc h.2)
  simpa only [Profile.Pays, profile, Profile.basin, B.loss_eq_of_reference C he,
    lt_self_iff_false, false_or, true_and, Disclosure.Pays, sub_sub_sub_cancel_right] using hp

end Basin

end Rati.SLT.Phase
