/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SublevelMarket
import RatiSLT.Phase.Pathwise

/-!
# Empirical disclosure without a second learning coefficient

Choose any nonnegative integrable observable in a finite-alphabet
singular learning problem. We identify summability of its sample
posterior means with a weighted sublevel budget. Only the original
model needs a Watanabe volume law.

There are two kinds of uniformity. At fixed positive temperature the
budget test holds almost surely for each observable, simultaneously
for every temperature schedule in a controlled interval. At effective
sample size comparable to nʳ, 0 < r < 1, one path event works for every
observable, schedule, power and basin at once.
-/

noncomputable section
namespace Rati.SLT

open MeasureTheory Filter Real Set SingularLearningTheory Disclosure
open scoped ENNReal

namespace Sublevel.Data

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} {S : Set W}
  {K F : W → ℝ} {c C t : ℝ}

/-- Keep the actual numerator instead of replacing it with a
power-log equivalent. It may even be zero. -/
theorem integral_bounds (h : Data ν S K) (hm : Measurable F) (hc : 0 ≤ c) (hC : 0 ≤ C)
    (ht : 0 ≤ t) {z : ℝ} (he : LikelihoodBounds S K F c C z t) :
    exp (-z) * laplaceIntegral ν S K (C * t) ≤ (∫ w in S, F w ∂ν) ∧
      (∫ w in S, F w ∂ν) ≤ exp z * laplaceIntegral ν S K (c * t) := by
  have hlo := (kernel h.region h.finite h.measurable h.nonneg (mul_nonneg hC ht)).const_mul
    (exp (-z))
  have hhi := (kernel h.region h.finite h.measurable h.nonneg (mul_nonneg hc ht)).const_mul
    (exp z)
  have hb (w) (hw : w ∈ S) :
      exp (-z) * exp (-(C * t * K w)) ≤ F w ∧ F w ≤ exp z * exp (-(c * t * K w)) := by
    rw [← exp_add, ← exp_add, ← sub_eq_add_neg, ← sub_eq_add_neg, mul_comm C t,
      mul_comm c t, mul_assoc, mul_assoc]
    exact he w hw
  have hi : IntegrableOn F S ν := by
    refine hhi.mono' hm.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem h.region] with w hw
    rw [norm_of_nonneg ((mul_pos (exp_pos _) (exp_pos _)).le.trans (hb w hw).1)]
    exact (hb w hw).2
  unfold laplaceIntegral
  rw [← integral_const_mul, ← integral_const_mul]
  exact ⟨setIntegral_mono_on hlo hi h.region fun w hw => (hb w hw).1,
    setIntegral_mono_on hi hhi h.region fun w hw => (hb w hw).2⟩

end Sublevel.Data

namespace Phase

open Frequencies
open scoped Topology

variable {X Ω : Type*} [MeasurableSpace X] [MeasurableSpace Ω]
  {q : Measure X} [IsProbabilityMeasure q] {P : Measure Ω} [IsProbabilityMeasure P]
  {Xs : ℕ → Ω → X} {ω : Ω} {n : ℕ} {β V a b ε r : ℝ}

theorem Noise.ae_diverges_on {D : ℕ → Ω → ℝ} (h : Noise P D)
    (τ : ℕ → ℕ) (ha : 0 ≤ a)
    {y : ℕ → ℝ} (hy : ∀ n, 0 ≤ y n) (hs : ¬Summable y) :
    ∀ᵐ ω ∂P, ¬Summable (fun n => exp (-(a * D (τ n) ω)) * y n) := by
  have ht : HasRateInProbability P (fun n ω => exp (-(a * D (τ n) ω)) * y n) y := by
    intro δ hδ
    obtain ⟨C, _, hc⟩ := h.tail
    have hl := (tendsto_exp_neg_atTop_nhds_zero.const_mul C)
    rw [mul_zero] at hl
    obtain ⟨t, ht, hu⟩ := ((eventually_ge_atTop (0 : ℝ)).and (hl.eventually_lt_const hδ)).exists
    refine ⟨exp (-(a * (2*t))), exp_pos _, 1, one_pos, Eventually.of_forall fun n => ?_⟩
    rw [← ofReal_measureReal, ENNReal.ofReal_le_ofReal_iff hδ.le]
    have he := hc (τ n) (2*t) (by positivity)
    rw [show -(2*t)/2 = -t by ring] at he
    refine le_trans (measureReal_mono ?_) (he.trans hu.le)
    intro ω hw
    by_contra hω
    refine hw ⟨mul_le_mul_of_nonneg_right (exp_le_exp.mpr ?_) (hy n),
      mul_le_mul_of_nonneg_right (exp_le_one_iff.mpr ?_) (hy n)⟩
    · exact neg_le_neg (mul_le_mul_of_nonneg_left (le_of_not_ge hω) ha)
    · exact neg_nonpos.mpr (mul_nonneg ha (h.nonneg _ _))
  exact ht.ae_diverges (Eventually.of_forall hy) hs

theorem Noise.ae_diverges {D : ℕ → Ω → ℝ} (h : Noise P D) (ha : 0 ≤ a)
    {y : ℕ → ℝ} (hy : ∀ n, 0 ≤ y n) (hs : ¬Summable y) :
    ∀ᵐ ω ∂P, ¬Summable (fun n => exp (-(a * D n ω)) * y n) :=
  h.ae_diverges_on id ha hy hs

namespace Basin

variable (B : Basin q)

/-- Base measure and loss in local coordinates. -/
abbrev base := priorMeasure B.φ univ
abbrev excess := excessLoss q B.p B.w₀

variable {g : (Fin B.d → ℝ) → ℝ}

/-- Weighted evidence with exactly the same empirical likelihood. -/
def charged (g : (Fin B.d → ℝ) → ℝ) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :=
  evidence B.p B.W (g * B.φ) β Xs n ω

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem charged_nonneg (hg : Cost B.base B.W g) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    0 ≤ B.charged g β Xs n ω := by
  refine setIntegral_nonneg B.standing.compact.measurableSet fun w hw => ?_
  exact mul_nonneg (exp_pos _).le (mul_nonneg (hg.nonneg w hw) (B.prior.nonneg hw))

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem tempered_nonneg (hg : Cost B.base B.W g) (β : ℝ) (Xs : ℕ → Ω → X) (n : ℕ) (ω : Ω) :
    0 ≤ temperedCost B.p B.W B.φ g β Xs n ω := by
  refine div_nonneg (B.charged_nonneg hg ..) (setIntegral_nonneg
    B.standing.compact.measurableSet fun w hw => ?_)
  exact mul_nonneg (exp_pos _).le (B.prior.nonneg hw)

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] in
theorem charged_kernel [Countable X] (hg : Cost B.base B.W g)
    (hw' : ∀ i, q {Xs i ω} ≠ 0) (β : ℝ) (hn : 0 < n) :
    B.charged g β Xs n ω = exp (-(β * (n * B.fit Xs (n, ω)))) *
      ∫ w in B.W, B.kernel β Xs n ω w ∂weightedPrior B.base g := by
  have hm := B.standing.compact.measurableSet
  rw [charged, evidence, weightedPrior,
    setIntegral_withDensity_eq_setIntegral_toReal_smul hg.measurable.ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top) _ hm,
    base, priorMeasure, Measure.restrict_univ, restrict_withDensity hm,
    integral_withDensity_eq_integral_toReal_smul₀
      (B.prior.continuousOn.aemeasurable hm).ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top), ← integral_const_mul]
  refine setIntegral_congr_fun hm fun w h => ?_
  rw [B.likelihood_kernel hw' β hn h, smul_eq_mul, smul_eq_mul, Pi.mul_apply,
    ENNReal.toReal_ofReal (B.prior.nonneg h), ENNReal.toReal_ofReal (hg.nonneg w h)]
  ring

theorem law : Volume B.base B.W B.excess B.lam B.m :=
  ⟨B.exponents, B.standing.compact.measurableSet,
    priorMeasure_ne_top B.standing.compact.measurableSet
      (B.prior.continuousOn.integrableOn_compact (μ := volume) B.standing.compact),
    B.excess_measurable, B.standing.rfv.excessLoss_nonneg⟩

theorem sublevelRegion : Sublevel.Region B.base B.W B.excess :=
  ⟨B.standing.compact, B.law.finite, B.law.measurable⟩

theorem weighted_data (hg : Cost B.base B.W g) :
    Sublevel.Data (weightedPrior B.base g) B.W B.excess :=
  ⟨B.law.region, hg.finite, B.law.measurable, B.law.nonneg⟩


variable [Fintype X] [Nonempty X] [MeasurableSingletonClass X] {z t : ℝ}

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] [MeasurableSingletonClass X] in
/-- Upper and lower bounds on the coefficient nβ suffice. The
schedule can use the entire path. -/
theorem kernel_window (hw : Regular q Xs ω) (hv : B.MomentBound V) (hn : 0 < n)
    (hβ : 0 < β) (he : ε ∈ Ioo (0 : ℝ) 1) (hs : (n : ℝ) * β ∈ Icc (a * t) (b * t))
    (hz : sensitivity q β V / (2 * ε) * countError q Xs n ω ≤ z) :
    LikelihoodBounds B.W B.excess (B.kernel β Xs n ω)
      (a * (1 - ε)) (b * (1 + ε)) z t := by
  intro w h
  have hK := B.standing.rfv.excessLoss_nonneg w h
  have hlo := mul_le_mul_of_nonneg_right hs.1 (mul_nonneg (sub_nonneg.mpr he.2.le) hK)
  have hhi := mul_le_mul_of_nonneg_right hs.2 (mul_nonneg (add_nonneg one_pos.le he.1.le) hK)
  obtain ⟨hl, hu⟩ := B.kernel_bounds hw hβ hv hn he.1 w h
  unfold excess
  exact ⟨(exp_le_exp.mpr (by linarith)).trans hl, hu.trans (exp_le_exp.mpr (by linarith))⟩

omit [MeasurableSpace Ω] [Nonempty X] [Fintype X] [MeasurableSingletonClass X] in
theorem ratio_bounds [Countable X] (hg : Cost B.base B.W g) (hs : ∀ i, q {Xs i ω} ≠ 0)
    (hn : 0 < n) (ha : 0 < a) (hb : 0 < b) (r : ℝ)
    (hk : LikelihoodBounds B.W B.excess (B.kernel β Xs n ω) a b z ((n : ℝ) ^ r)) :
    exp (-(2*z)) * Sublevel.ratio (weightedPrior B.base g) B.W B.excess
      B.base B.W B.excess r b a n ≤ temperedCost B.p B.W B.φ g β Xs n ω ∧
    temperedCost B.p B.W B.φ g β Xs n ω ≤
      exp (2*z) * Sublevel.ratio (weightedPrior B.base g) B.W B.excess
        B.base B.W B.excess r a b n := by
  have h : Sublevel.Data B.base B.W B.excess :=
    ⟨B.law.region, B.law.finite, B.law.measurable, B.law.nonneg⟩
  have ht := rpow_nonneg (Nat.cast_nonneg (α := ℝ) n) r
  have hd := h.integral_bounds (B.kernel_measurable ..) ha.le hb.le ht hk
  have hu := (B.weighted_data hg).integral_bounds (B.kernel_measurable ..) ha.le hb.le ht hk
  have hp := mul_pos (exp_pos (-z)) (B.law.positive (mul_nonneg hb.le ht))
  have he : temperedCost B.p B.W B.φ g β Xs n ω = B.charged g β Xs n ω /
      evidence B.p B.W B.φ β Xs n ω := rfl
  rw [he, B.charged_kernel hg hs β hn, B.evidence_kernel hs β hn,
    mul_div_mul_left _ _ (exp_pos _).ne', Sublevel.ratio, Sublevel.ratio,
    show -(2*z) = -z - z by ring, show 2*z = z - -z by ring,
    exp_sub, exp_sub, div_mul_div_comm, div_mul_div_comm]
  exact ⟨div_le_div₀ ((mul_nonneg (exp_pos _).le (laplace_ge ..)).trans hu.1)
    hu.1 (hp.trans_le hd.1) hd.2,
    div_le_div₀ (mul_nonneg (exp_pos _).le (laplace_ge ..)) hu.2 hp hd.1⟩


/-- The observable generates this discount on a single realized stream. -/
def discounts (g : (Fin B.d → ℝ) → ℝ) (Xs : ℕ → Ω → X) (ω : Ω) (u : ℕ → ℝ) : Pay :=
  fun n => temperedCost B.p B.W B.φ g (u n) Xs n ω

/-- The summability budget, tested on untempered population loss. -/
def affordable (g : (Fin B.d → ℝ) → ℝ) (r : ℝ) :=
  Sublevel.Bounded (weightedPrior B.base g) B.W B.excess (B.lam + r⁻¹) (B.m - 1)

theorem compare_series {f y : ℕ → ℝ} (hy : ∀ n, 0 ≤ y n)
    (hs : Summable f) (he : ∀ᶠ n in atTop, y n ≤ f n) : Summable y := by
  refine hs.of_norm_bounded_eventually ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [he] with n hn
  rwa [norm_of_nonneg (hy n)]

omit [MeasurableSpace Ω] [Fintype X] [Nonempty X] [MeasurableSingletonClass X] in
theorem test [Countable X] (hg : Cost B.base B.W g) (hs : ∀ i, q {Xs i ω} ≠ 0)
    (ha : 0 < a) (hb : 0 < b) {u z : ℕ → ℝ} (r : ℝ)
    (hk : ∀ᶠ n in atTop, LikelihoodBounds B.W B.excess (B.kernel (u n) Xs n ω)
      a b (z n) ((n : ℝ) ^ r)) :
    let d := B.discounts g Xs ω u
    let R := Sublevel.ratio (weightedPrior B.base g) B.W B.excess B.base B.W B.excess r
    (Summable d → Summable (fun n => exp (-(2 * z n)) * R b a n)) ∧
    (Summable (fun n => exp (2 * z n) * R a b n) → Summable d) := by
  have he := (hk.and (eventually_gt_atTop 0)).mono fun _ h =>
    B.ratio_bounds hg hs h.2 ha hb r h.1
  exact ⟨fun h => compare_series (fun _ => mul_nonneg (exp_pos _).le
    (Sublevel.ratio_nonneg ..)) h (he.mono fun _ h' => h'.1),
    fun h => compare_series (fun _ => B.tempered_nonneg hg ..) h (he.mono fun _ h' => h'.2)⟩

omit [Fintype X] [Nonempty X] [MeasurableSingletonClass X] [MeasurableSpace Ω]
  [IsProbabilityMeasure q] in
theorem boundary_iff (hg : Cost B.base B.W g) (u : ℕ → ℝ) (Xs : ℕ → Ω → X) (ω : Ω)
    (r : ℝ) :
    Boundary (B.discounts g Xs ω u) (¬B.affordable g r) ↔
      (Summable (B.discounts g Xs ω u) ↔ B.affordable g r) := by
  rw [Disclosure.boundary_iff (d := B.discounts g Xs ω u)
    (fun _ => B.tempered_nonneg hg ..), not_iff_not]

omit [Fintype X] [Nonempty X] [MeasurableSpace Ω] [MeasurableSingletonClass X] in
theorem inductor_iff {u : ℕ → ℝ}
    {f : C(Fin B.d → ℝ, ℝ)}
    (h : Boundary (B.discounts (Sublevel.Region.square f) Xs ω u)
      (¬B.affordable (Sublevel.Region.square f) r)) :
    LogicalInduction.IsLogicalInductorStream worlds reward desks
      (quotes (B.discounts (Sublevel.Region.square f) Xs ω u)) ↔
      f ∈ B.sublevelRegion.ideal (B.lam + r⁻¹) (B.m - 1) := by
  have hg := B.sublevelRegion.cost f
  rw [criterion_iff (d := B.discounts (Sublevel.Region.square f) Xs ω u)
    (fun _ => B.tempered_nonneg hg ..), (B.boundary_iff hg u Xs ω r).mp h]
  rfl

omit [MeasurableSpace Ω] [IsProbabilityMeasure q] [MeasurableSingletonClass X] in
theorem fixed_window (hw : Regular q Xs ω) (hv : B.MomentBound V)
    (hn : 0 < n) (ha : 0 < a) (he : ε ∈ Ioo (0 : ℝ) 1) (hs : β ∈ Icc a b)
    (hd : 0 ≤ countError q Xs n ω) :
    LikelihoodBounds B.W B.excess (B.kernel β Xs n ω)
      (a * (1 - ε)) (b * (1 + ε)) (sensitivity q b V / ε * countError q Xs n ω / 2)
        ((n : ℝ) ^ (1 : ℝ)) := by
  refine B.kernel_window hw hv hn (ha.trans_le hs.1) he ?_ ?_
  · rw [Real.rpow_one, mul_comm (n : ℝ)]
    exact ⟨mul_le_mul_of_nonneg_right hs.1 (Nat.cast_nonneg _),
      mul_le_mul_of_nonneg_right hs.2 (Nat.cast_nonneg _)⟩
  rw [show ∀ x y z : ℝ, x / y * z / 2 = x / (2 * y) * z from fun _ _ _ => by ring]
  refine mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right ?_
    (mul_nonneg (by norm_num) he.1.le)) hd
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hs.2 hv.pos.le) (weight_nonneg q)) (by norm_num)


/-- All fixed or adaptive temperatures in a compact positive interval.
Only the summable direction requires an exponential moment. The lower
bound gives exploitation at every bounded temperature. -/
theorem adaptive_boundary (hiid : IsIIDSample q Xs P) (hg : Cost B.base B.W g)
    (hv : B.MomentBound V) (ha : 0 < a) (hb : 0 < b)
    (hc : B.affordable g 1 → sensitivity q b V < 1 / 2) :
    ∀ᵐ ω ∂P, ∀ u : ℕ → ℝ, (∀ᶠ n in atTop, u n ∈ Icc a b) →
      Boundary (B.discounts g Xs ω u) (¬B.affordable g 1) := by
  have hs := sensitivity_nonneg (q := q) hb hv.pos
  have hex : ∃ ε ∈ Ioo (0 : ℝ) 1, B.affordable g 1 → sensitivity q b V / ε < 1 / 2 := by
    by_cases h : B.affordable g 1
    · obtain ⟨ε, hε, hε'⟩ := exists_between (show 2 * sensitivity q b V < 1 by linarith [hc h])
      have hp : 0 < ε := by linarith
      exact ⟨ε, ⟨hp, hε'⟩, fun _ => (div_lt_iff₀ hp).mpr (by linarith)⟩
    exact ⟨1/2, by constructor <;> norm_num, fun h' => (h h').elim⟩
  obtain ⟨ε, he, hu⟩ := hex
  let c := sensitivity q b V / ε
  have hc' : 0 ≤ c := div_nonneg hs he.1.le
  have ha' := mul_pos ha (sub_pos.mpr he.2)
  have hb' := mul_pos hb (add_pos one_pos he.1)
  have hd := Frequencies.noise hiid
  have ht := B.weighted_data hg
  let z := fun n ω => c * countError q Xs n ω / 2
  have he' : ∀ᵐ ω ∂P, ∀ u : ℕ → ℝ, (∀ᶠ n in atTop, u n ∈ Icc a b) →
      let d := B.discounts g Xs ω u
      let R := Sublevel.ratio (weightedPrior B.base g) B.W B.excess B.base B.W B.excess 1
      (Summable d → Summable (fun n => exp (-(c * countError q Xs n ω)) *
        R (b * (1 + ε)) (a * (1 - ε)) n)) ∧
      (Summable (fun n => exp (c * countError q Xs n ω) *
        R (a * (1 - ε)) (b * (1 + ε)) n) → Summable d) := by
    filter_upwards [regular hiid] with ω hw u hv'
    have hk := (hv'.and (eventually_gt_atTop 0)).mono fun n h =>
      B.fixed_window hw hv h.2 ha he h.1 (hd.nonneg _ _)
    simpa only [show ∀ x : ℝ, 2 * (x / 2) = x from fun _ => by ring, z, c] using
      (B.test hg hw.support ha' hb' (z := fun n => z n ω) 1 hk)
  by_cases h : B.affordable g 1
  · have hl := (Sublevel.summable_ratio_iff ht B.law one_pos ha' hb').mpr h
    filter_upwards [he', hd.ae_summable hc' (hu h) (fun _ => Sublevel.ratio_nonneg ..) hl]
      with ω hw hy u hw'
    exact (B.boundary_iff hg u Xs ω 1).mpr (iff_of_true ((hw u hw').2 hy) h)
  have hl := mt (Sublevel.summable_ratio_iff ht B.law one_pos hb' ha').mp h
  filter_upwards [he', hd.ae_diverges hc' (fun _ => Sublevel.ratio_nonneg ..) hl]
    with ω hw hy u hw'
  exact (B.boundary_iff hg u Xs ω 1).mpr (iff_of_false (mt (hw u hw').1 hy) h)


end Basin

/-- A polynomial effective sample size, even up to arbitrary oscillating
positive factors in a fixed compact interval. -/
structure PowerCalendar (u : ℕ → ℝ) (r : ℝ) : Prop where
  pos : 0 < r
  sublinear : r < 1
  scale : ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ᶠ n : ℕ in atTop,
    (n : ℝ) * u n ∈ Icc (a * (n : ℝ) ^ r) (b * (n : ℝ) ^ r)

variable {u : ℕ → ℝ}

theorem PowerCalendar.of_scale (hr : r ∈ Ioo (0 : ℝ) 1)
    {v : ℕ → ℝ} (ha : 0 < a) (hb : 0 < b) (hv : ∀ᶠ n in atTop, v n ∈ Icc a b) :
    PowerCalendar (fun n => v n * (n : ℝ) ^ (r - 1)) r := by
  refine ⟨hr.1, hr.2, a, ha, b, hb, ?_⟩
  filter_upwards [hv, eventually_gt_atTop 0] with n h hn
  have hp : 0 < (n : ℝ) := by positivity
  rw [rpow_sub hp, rpow_one, mul_left_comm, mul_div_cancel₀ _ hp.ne']
  exact ⟨mul_le_mul_of_nonneg_right h.1 (by positivity),
    mul_le_mul_of_nonneg_right h.2 (by positivity)⟩

theorem PowerCalendar.positive (h : PowerCalendar u r) :
    ∀ᶠ n in atTop, 0 < u n := by
  obtain ⟨_, ha, _, _, h'⟩ := h.scale
  filter_upwards [h', eventually_gt_atTop 0] with n he hn
  exact pos_of_mul_pos_right ((mul_pos ha (rpow_pos_of_pos (Nat.cast_pos.mpr hn) r)).trans_le
    he.1) (Nat.cast_nonneg _)

theorem PowerCalendar.diverges (h : PowerCalendar u r) :
    Tendsto (fun n => n * u n) atTop atTop := by
  obtain ⟨a, ha, _, _, hs⟩ := h.scale
  exact tendsto_atTop_mono' _ (hs.mono fun _ hn => hn.1)
    (((tendsto_rpow_atTop h.pos).comp tendsto_natCast_atTop_atTop).const_mul_atTop ha)

theorem PowerCalendar.log_limit (h : PowerCalendar u r) :
    Tendsto (fun n => u n * log n) atTop (𝓝 0) := by
  obtain ⟨_, _, b, _, h'⟩ := h.scale
  have ht := ((isLittleO_log_rpow_atTop (sub_pos.mpr h.sublinear)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop).const_mul b
  rw [mul_zero] at ht
  refine squeeze_zero' (h.positive.mono fun n hn => mul_nonneg hn.le (log_natCast_nonneg _))
    ?_ ht
  filter_upwards [h', eventually_gt_atTop 0] with n he hpos
  have hp : 0 < (n : ℝ) := by positivity
  simp only [Function.comp_def, rpow_sub hp, rpow_one]
  calc
    _ = ((n : ℝ) * u n) * log n / n := by field_simp
    _ ≤ (b * (n : ℝ) ^ r) * log n / n := div_le_div_of_nonneg_right
      (mul_le_mul_of_nonneg_right he.2 (log_natCast_nonneg _)) hp.le
    _ = b * (log n / (n / (n : ℝ) ^ r)) := by rw [div_div_eq_mul_div]; ring

theorem PowerCalendar.log_bound (h : PowerCalendar u r) :
    ∀ᶠ n in atTop, u n * log n ≤ 1 :=
  h.log_limit.eventually_le_const one_pos

/-- The exponent is identifiable from an adaptive schedule with
arbitrary bounded positive prefactors. -/
theorem PowerCalendar.log_scale (h : PowerCalendar u r) :
    Tendsto (fun n => log (n * u n) / log n) atTop (𝓝 r) := by
  obtain ⟨a, ha, b, hb, he⟩ := h.scale
  have hl (c : ℝ) (hc : 0 < c) :
      Tendsto (fun n : ℕ => log (c * (n : ℝ) ^ r) / log n) atTop (𝓝 r) := by
    have hh := (tendsto_const_nhds (x := log c) |>.div_atTop Profile.log_top).add_const r
    rw [zero_add] at hh
    refine hh.congr' ?_
    filter_upwards [Profile.log_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn'
    have hp : 0 < (n : ℝ) := by positivity
    rw [log_mul hc.ne' (by positivity), log_rpow hp, add_div, mul_div_cancel_right₀ _ hn.ne']
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (hl a ha) (hl b hb) ?_ ?_
  · filter_upwards [he, eventually_gt_atTop 0] with n hn hn'
    exact div_le_div_of_nonneg_right (log_le_log (by positivity) hn.1) (log_natCast_nonneg _)
  filter_upwards [he, h.diverges.eventually_gt_atTop 0] with n hn hn'
  exact div_le_div_of_nonneg_right (log_le_log hn' hn.2) (log_natCast_nonneg _)

/-- Above the square-root scale a one-standard-deviation lead
outgrows every fixed multiple of the geometric penalty. -/
theorem PowerCalendar.sqrt_top (h : PowerCalendar u r) (hr : 1 / 2 < r) :
    Tendsto (fun n => u n * √(n : ℝ) / log n) atTop atTop := by
  obtain ⟨a, ha, _, _, he⟩ := h.scale
  have hl := (isLittleO_log_rpow_atTop (sub_pos.mpr hr)).tendsto_div_nhds_zero.comp
    tendsto_natCast_atTop_atTop
  have hp : ∀ᶠ n : ℕ in atTop, 0 < log n / (n : ℝ) ^ (r - 1/2) := by
    filter_upwards [Profile.log_top.eventually_gt_atTop 0, eventually_gt_atTop 0] with n hn hn'
    exact div_pos hn (by positivity)
  have ht := tendsto_inv_nhdsGT_zero.comp (tendsto_nhdsWithin_iff.mpr ⟨hl, hp⟩)
  refine tendsto_atTop_mono' _ ?_ (ht.const_mul_atTop ha)
  filter_upwards [he, eventually_gt_atTop 0] with n hn hn'
  have hn₀ : 0 < (n : ℝ) := by positivity
  simp only [Function.comp_def, inv_div, ← mul_div_assoc, rpow_sub hn₀, ← sqrt_eq_rpow]
  apply div_le_div_of_nonneg_right _ (log_natCast_nonneg _)
  rw [div_le_iff₀ (sqrt_pos.mpr hn₀), mul_assoc, mul_self_sqrt hn₀.le, mul_comm (u n)]
  exact hn.1

variable [Fintype X] [Nonempty X] [MeasurableSingletonClass X]

/-- One full-probability event, independent of the choice of calendar,
statistical problem and observable. -/
structure Frequencies.Tame (q : Measure X) (Xs : ℕ → Ω → X) (ω : Ω)
    : Prop extends Regular q Xs ω where
  control : ∀ᶠ n in atTop, countError q Xs n ω ≤ log n

theorem Frequencies.tame (hiid : IsIIDSample q Xs P) : ∀ᵐ ω ∂P, Tame q Xs ω := by
  filter_upwards [regular hiid, (Frequencies.noise hiid).sublog 1 one_pos] with ω hw he
  exact ⟨hw, by simpa only [one_mul] using he⟩

namespace Basin

variable (B : Basin q) {g : (Fin B.d → ℝ) → ℝ}

omit [IsProbabilityMeasure q] [MeasurableSpace Ω] [MeasurableSingletonClass X] in
theorem annealed_window (hw : Tame q Xs ω) (hu : PowerCalendar u r) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∃ z : ℝ, ∀ᶠ n in atTop,
      LikelihoodBounds B.W B.excess (B.kernel (u n) Xs n ω) a b z ((n : ℝ) ^ r) := by
  obtain ⟨V, hv⟩ := B.exists_momentBound
  obtain ⟨a, ha, b, hb, he⟩ := hu.scale
  have hε : (1 / 2 : ℝ) ∈ Ioo (0 : ℝ) 1 := by constructor <;> norm_num
  refine ⟨_, mul_pos ha (sub_pos.mpr hε.2), _, mul_pos hb (add_pos one_pos hε.1),
    sensitivity q 1 V, ?_⟩
  filter_upwards [hw.control, he, hu.positive, hu.log_bound, eventually_gt_atTop 0]
    with n hd hn hp hl hn'
  refine B.kernel_window hw.toRegular hv hn' hp hε hn ?_
  have hz := (mul_le_mul_of_nonneg_left hd hp.le).trans hl
  rw [show (2 : ℝ) * (1 / 2) = 1 by norm_num, div_one,
    show sensitivity q (u n) V * countError q Xs n ω =
      (u n * countError q Xs n ω) * sensitivity q 1 V by unfold sensitivity; ring]
  exact mul_le_of_le_one_left (sensitivity_nonneg one_pos hv.pos) hz


omit [MeasurableSpace Ω] [MeasurableSingletonClass X] in
/-- The original population budget for every sublinear adaptive
power calendar, without a small-temperature constant or assumptions
on the cost-weighted singularity. -/
theorem annealed_boundary (hw : Tame q Xs ω) (hu : PowerCalendar u r)
    (hg : Cost B.base B.W g) :
    Boundary (B.discounts g Xs ω u) (¬B.affordable g r) := by
  obtain ⟨a, ha, b, hb, z, he⟩ := B.annealed_window hw hu
  obtain ⟨hl, hh⟩ := B.test hg hw.support ha hb (z := fun _ => z) r he
  have hd := B.weighted_data hg
  refine (B.boundary_iff hg u Xs ω r).mpr ⟨fun h => ?_, fun h => ?_⟩
  · exact (Sublevel.summable_ratio_iff hd B.law hu.pos hb ha).mp
      ((summable_mul_left_iff (exp_pos _).ne').mp (hl h))
  exact hh (((Sublevel.summable_ratio_iff hd B.law hu.pos ha hb).mpr h).mul_left _)

omit [Fintype X] in
/-- The ideal of all unexploitable squared observables on the same
realized stream. In particular the observable and exponent can be
selected after inspecting that stream. -/
theorem annealed_ideals [Finite X] (hiid : IsIIDSample q Xs P) :
    ∀ᵐ ω ∂P, ∀ (B : Basin q) (f : C(Fin B.d → ℝ, ℝ)) (r : ℝ) (u : ℕ → ℝ),
      PowerCalendar u r →
        (LogicalInduction.IsLogicalInductorStream worlds reward desks
          (quotes (B.discounts (Sublevel.Region.square f) Xs ω u)) ↔
          f ∈ B.sublevelRegion.ideal (B.lam + r⁻¹) (B.m - 1)) := by
  let := Fintype.ofFinite X
  filter_upwards [Frequencies.tame hiid] with ω hw B f r u hu
  exact B.inductor_iff (B.annealed_boundary hw hu (B.sublevelRegion.cost f))

end Basin
end Phase
end Rati.SLT
