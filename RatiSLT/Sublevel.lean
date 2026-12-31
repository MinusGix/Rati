/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LossWeight
import Mathlib.Analysis.PSeries

/-!
# Sublevel budgets and weighted integrability

At resolution n inspect the prior mass of the loss sublevel at exp(-n).
We charge it at rate exp(sn) n^(-t). Every finite bill depends on the
sublevel filtration alone. The existence of a common finite budget
recovers the learning coefficient and, at the boundary, multiplicity.

For the prior weighted by |f|², bounded bills define ideals of
continuous observables on a compact region. At t = 0 the condition is
local integrability of |f|² K^(-s), including the correct convention
on the exact zero set. This is the real weighted integrability test,
without any coherence assertion for a sheaf of analytic germs.
-/

noncomputable section

namespace Rati.SLT.Sublevel

open Filter MeasureTheory Real Set Asymptotics Topology SingularLearningTheory
open scoped ENNReal

variable {X : Type*} [MeasurableSpace X] {μ : Measure X} {S : Set X}
  {K L : X → ℝ} {s t l m : ℝ}

/-- A unit increase in resolution divides the loss threshold by e. -/
def radius (n : ℕ) := exp (-(n : ℝ))

theorem radius_pos (n : ℕ) : 0 < radius n := exp_pos _

theorem radius_anti : Antitone radius := fun _ _ h => exp_le_exp.mpr
  (neg_le_neg (Nat.cast_le.mpr h))

theorem radius_limit : Tendsto radius atTop (𝓝[>] 0) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_exp_neg_atTop_nhds_zero.comp
    tendsto_natCast_atTop_atTop, Eventually.of_forall radius_pos⟩

def weight (s t : ℝ) (n : ℕ) := exp (s * n) * (n : ℝ) ^ (-t)

theorem weight_nonneg (s t : ℝ) (n : ℕ) : 0 ≤ weight s t n :=
  mul_nonneg (exp_pos _).le (rpow_nonneg (Nat.cast_nonneg _) _)

/-- The bill for the first N tests, including the unit sublevel
when t = 0. The n = 0 term vanishes for nonzero t. -/
def bill (μ : Measure X) (S : Set X) (K : X → ℝ) (s t : ℝ) (N : ℕ) :=
  ∑ n ∈ Finset.range N, weight s t n * sublevelVol μ S K (radius n)

/-- A single finite resource bound, uniform in resolution. -/
def Bounded (μ : Measure X) (S : Set X) (K : X → ℝ) (s t : ℝ) :=
  ∃ C : ℝ, ∀ N, bill μ S K s t N ≤ C

theorem bounded_iff :
    Bounded μ S K s t ↔ Summable (fun n => weight s t n * sublevelVol μ S K (radius n)) := by
  have hn (n) := mul_nonneg (weight_nonneg s t n) (sublevelVol_nonneg μ S K (radius n))
  exact ⟨fun ⟨_, h⟩ => summable_of_sum_range_le hn h, fun h =>
    ⟨_, fun N => h.sum_le_tsum (Finset.range N) (fun n _ => hn n)⟩⟩

theorem bill_mono (hf : μ S ≠ ⊤) (h : ∀ x ∈ S, L x ≤ K x) (s t : ℝ) (N : ℕ) :
    bill μ S K s t N ≤ bill μ S L s t N := by
  refine Finset.sum_le_sum fun n _ => mul_le_mul_of_nonneg_left ?_ (weight_nonneg _ _ _)
  exact ENNReal.toReal_mono (measure_ne_top_of_subset inter_subset_left hf)
    (measure_mono fun x hx => ⟨hx.1, (h x hx.1).trans hx.2⟩)

theorem Bounded.mono (hl : Bounded μ S L s t) (hf : μ S ≠ ⊤)
    (h : ∀ x ∈ S, L x ≤ K x) : Bounded μ S K s t :=
  hl.imp fun _ hc N => (bill_mono hf h _ _ N).trans (hc N)

private theorem decay (b : ℝ) {a : ℝ} (ha : a < 0) :
    Tendsto (fun n : ℕ => exp (a * n) * (n : ℝ) ^ b) atTop (𝓝 0) := by
  simpa only [Function.comp_def, neg_neg, mul_comm] using
    (tendsto_rpow_mul_exp_neg_mul_atTop_nhds_zero b (-a) (neg_pos.mpr ha)).comp
      tendsto_natCast_atTop_atTop

theorem series (a b : ℝ) :
    Summable (fun n : ℕ => exp (a * n) * (n : ℝ) ^ b) ↔ a < 0 ∨ a = 0 ∧ b < -1 := by
  rcases lt_trichotomy a 0 with h|rfl|h
  · refine iff_of_true ?_ (.inl h)
    refine Summable.of_norm_bounded_eventually
      (Real.summable_nat_rpow.mpr (by norm_num : (-2 : ℝ) < -1)) ?_
    rw [Nat.cofinite_eq_atTop]
    filter_upwards [(decay (b + 2) h).eventually_lt_const one_pos,
      eventually_gt_atTop 0] with n hn hn'
    have hp : 0 < (n : ℝ) := by positivity
    rw [norm_of_nonneg (mul_nonneg (exp_pos _).le (rpow_nonneg hp.le _)),
      rpow_neg hp.le, ← one_div, le_div_iff₀ (by positivity)]
    rw [rpow_add hp, ← mul_assoc] at hn
    exact hn.le
  · simp [Real.summable_nat_rpow]
  refine iff_of_false (fun hs => ?_) (by simp [h.not_gt, h.ne'])
  have ht := hs.tendsto_atTop_zero.mul (decay (-b) (neg_lt_zero.mpr h))
  rw [zero_mul] at ht
  have hc : Tendsto (fun _ : ℕ => (1 : ℝ)) atTop (𝓝 0) := by
    refine ht.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    rw [neg_mul, exp_neg, rpow_neg (Nat.cast_nonneg _)]
    field_simp
  exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds hc)

/-- The singular volume law is exactly the information needed to
read off both budget thresholds. No leading constant is required. -/
theorem threshold (h : HasLLCExponentsOn μ S K l m) :
    Bounded μ S K s t ↔ s < l ∨ s = l ∧ m < t := by
  have hr : (fun n => weight s t n * sublevelVol μ S K (radius n)) =Θ[atTop]
      (fun n : ℕ => exp ((s - l) * n) * (n : ℝ) ^ (m - 1 - t)) := by
    refine ((isTheta_refl (weight s t) atTop).mul
      (h.comp_tendsto radius_limit)).trans_eventuallyEq ?_
    filter_upwards [eventually_gt_atTop 0] with n hn
    simp only [weight, Function.comp_apply, llcScale, radius, rpow_def_of_pos (exp_pos _),
      log_exp, neg_neg]
    rw [mul_mul_mul_comm, ← exp_add, ← rpow_add (by positivity : 0 < (n : ℝ))]
    ring_nf
  rw [bounded_iff, hr.summable_iff_nat, series, sub_neg, sub_eq_zero]
  exact or_congr Iff.rfl (and_congr_right fun _ => by constructor <;> intro h' <;> linarith)

/-! ## Finite comparison with the truncated inverse power -/

/-- Clip the loss to [exp(-N), 1] before taking its negative power. -/
def truncated (s : ℝ) (N : ℕ) (x : ℝ) :=
  (max (radius N) (min 1 x)) ^ (-s)

theorem truncated_pos (s : ℝ) (N : ℕ) (x : ℝ) : 0 < truncated s N x :=
  rpow_pos_of_pos ((radius_pos N).trans_le (le_max_left _ _)) _

theorem truncated_mono (hs : 0 ≤ s) {n N : ℕ} (hn : n ≤ N) (x : ℝ) :
    truncated s n x ≤ truncated s N x :=
  rpow_le_rpow_of_nonpos ((radius_pos N).trans_le (le_max_left _ _))
    (max_le_max (radius_anti hn) le_rfl) (neg_nonpos.mpr hs)

theorem truncated_sat (s : ℝ) {N : ℕ} {x : ℝ} (hx : x ≤ radius N) :
    truncated s N x = exp (s * N) := by
  rw [truncated, max_eq_left ((min_le_right 1 x).trans hx), radius, rpow_def_of_pos (exp_pos _),
    log_exp, neg_mul_neg, mul_comm]

theorem truncated_le (hs : 0 ≤ s) (N : ℕ) (x : ℝ) :
    truncated s N x ≤ exp (s * N) := by
  rw [← truncated_sat s (le_refl (radius N))]
  exact rpow_le_rpow_of_nonpos ((radius_pos N).trans_le (le_max_left _ _))
    (by rw [max_eq_left (min_le_right _ _)]; exact le_max_left ..) (neg_nonpos.mpr hs)

/-- The cost of one point in the first N sublevel tests, scaled
so that an accepted point at every test costs exactly exp(s N). -/
def charge (s : ℝ) (N : ℕ) (x : ℝ) :=
  1 + (exp s - 1) * ∑ n ∈ Finset.range N, if x ≤ radius n then exp (s * n) else 0

theorem charge_sat (s : ℝ) {N : ℕ} {x : ℝ} (hx : x ≤ radius N) :
    charge s N x = exp (s * N) := by
  induction N with
  | zero => simp [charge]
  | succ n ih =>
    have h := hx.trans (radius_anti (Nat.le_succ n))
    rw [charge, Finset.sum_range_succ, ite_eq_left h, mul_add, ← add_assoc, ← charge, ih h,
      Nat.cast_succ, mul_add, mul_one, exp_add]
    ring

/-- This sandwich holds pointwise, for every loss, every resolution
and any prior. The comparison factor is independent of N. -/
theorem charge_bounds (hs : 0 ≤ s) (N : ℕ) (x : ℝ) :
    truncated s N x ≤ charge s N x ∧ charge s N x ≤ exp s * truncated s N x := by
  induction N with
  | zero =>
    simpa [truncated, radius, charge, max_eq_left (min_le_left (1:ℝ) x)] using hs
  | succ n ih =>
    by_cases h : x ≤ radius n
    · have he : charge s (n + 1) x = exp (s * (↑(n + 1) : ℝ)) := by
        rw [charge, Finset.sum_range_succ, ite_eq_left h, mul_add, ← add_assoc, ← charge,
          charge_sat s h, Nat.cast_succ, mul_add, mul_one, exp_add]
        ring
      rw [he]
      refine ⟨truncated_le hs _ _, ?_⟩
      have hh := mul_le_mul_of_nonneg_left (truncated_mono hs (Nat.le_succ n) x) (exp_pos s).le
      rw [truncated_sat s h, mul_comm (exp s), ← exp_add] at hh
      simpa only [Nat.cast_succ, mul_add, mul_one] using hh
    have hu : radius n ≤ min 1 x := le_min (by simp [radius]) (lt_of_not_ge h).le
    have he : charge s (n + 1) x = charge s n x := by
      rw [charge, Finset.sum_range_succ, ite_eq_right h, add_zero, charge]
    rw [he, truncated, max_eq_right ((radius_anti (Nat.le_succ n)).trans hu)]
    rwa [truncated, max_eq_right hu] at ih

theorem truncated_integrable (hf : μ S ≠ ⊤) (hk : Measurable K) (hs : 0 ≤ s) (N : ℕ) :
    IntegrableOn (fun x => truncated s N (K x)) S μ := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hf.lt_top⟩
  refine (integrable_const (μ := μ.restrict S) (exp (s * N))).mono' ?_ (Eventually.of_forall ?_)
  · exact ((measurable_const.max (measurable_const.min hk)).pow_const (-s)).aestronglyMeasurable
  intro x
  rw [norm_of_nonneg (truncated_pos _ _ _).le]
  exact truncated_le hs _ _

theorem charge_integral (hf : μ S ≠ ⊤) (hk : Measurable K) (s : ℝ) (N : ℕ) :
    IntegrableOn (fun x => charge s N (K x)) S μ ∧
    (∫ x in S, charge s N (K x) ∂μ) = μ.real S + (exp s - 1) * bill μ S K s 0 N := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hf.lt_top⟩
  let A := fun n => {x | K x ≤ radius n}
  let F := fun n => (A n).indicator (fun _ => exp (s * n))
  have ha (n) : MeasurableSet (A n) := measurableSet_le hk measurable_const
  have hi (n) : Integrable (F n) (μ.restrict S) := (integrable_const _).indicator (ha n)
  have he : (fun x => charge s N (K x)) =
      fun x => 1 + (exp s - 1) * ∑ n ∈ Finset.range N, F n x := by
    simp [charge, F, A, Set.indicator]
  rw [he]
  have ht := (integrable_finsetSum (Finset.range N)
    (fun n _ => hi n)).const_mul (exp s - 1)
  refine ⟨(integrable_const _).add ht, ?_⟩
  rw [integral_add (integrable_const _) ht, integral_const_mul,
    integral_finsetSum _ (fun n _ => hi n), setIntegral_const, smul_eq_mul, mul_one]
  congr 2
  refine Finset.sum_congr rfl fun n _ => ?_
  unfold F
  rw [setIntegral_indicator (ha n), setIntegral_const]
  simp [weight, A, smul_eq_mul, measureReal_def, sublevelVol, mul_comm]

/-- Non-asymptotic bounds in both directions. The prior may
charge the exact zero set and the loss may have no volume law. -/
theorem finite_bounds (hf : μ S ≠ ⊤) (hk : Measurable K) (hs : 0 ≤ s) (N : ℕ) :
    let T := ∫ x in S, truncated s N (K x) ∂μ
    let A := μ.real S + (exp s - 1) * bill μ S K s 0 N
    T ≤ A ∧ A ≤ exp s * T := by
  obtain ⟨hi, he⟩ := charge_integral hf hk s N
  have ht := truncated_integrable hf hk hs N
  dsimp only
  rw [← he, ← integral_const_mul]
  exact ⟨integral_mono ht hi fun _ => (charge_bounds hs N _).1,
    integral_mono hi (ht.const_mul _) fun _ => (charge_bounds hs N _).2⟩

/-- An inverse moment also requires zero mass at exact zero.
Otherwise the real-valued convention for zero to a negative power
would make an atom look harmless. -/
def Moment (μ : Measure X) (S : Set X) (K : X → ℝ) (s : ℝ) :=
  (∀ᵐ x ∂μ.restrict S, 0 < K x) ∧ IntegrableOn (fun x => K x ^ (-s)) S μ

theorem moment_iff (hf : μ S ≠ ⊤) (hk : Measurable K) (hs : 0 < s) :
    Moment μ S K s ↔ Bounded μ S K s 0 := by
  let : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hf.lt_top⟩
  have hp : 0 < exp s - 1 := sub_pos.mpr (one_lt_exp_iff.mpr hs)
  constructor
  · rintro ⟨hpos, hi⟩
    have hi' := (integrable_const (μ := μ.restrict S) (1 : ℝ)).add hi
    refine ⟨(exp s * (∫ x in S, 1 + K x ^ (-s) ∂μ) - μ.real S) / (exp s - 1), fun N => ?_⟩
    rw [le_div_iff₀ hp, mul_comm, le_sub_iff_add_le']
    refine (finite_bounds hf hk hs.le N).2.trans (mul_le_mul_of_nonneg_left
      (integral_mono_ae (truncated_integrable hf hk hs.le N) hi' ?_) (exp_pos _).le)
    filter_upwards [hpos] with x hx
    rcases le_total (K x) 1 with h|h
    · rw [truncated, min_eq_right h]
      exact (rpow_le_rpow_of_nonpos hx (le_max_right _ _) (neg_nonpos.mpr hs.le)).trans
        (le_add_of_nonneg_left one_pos.le)
    rw [truncated, min_eq_left h, max_eq_right (by simp [radius]), one_rpow]
    exact le_add_of_nonneg_right (rpow_nonneg hx.le _)
  rintro ⟨B, hb⟩
  let F (N : ℕ) (x : X) := ENNReal.ofReal (truncated s N (K x))
  have hm (N : ℕ) : Measurable (F N) :=
    ((measurable_const.max (measurable_const.min hk)).pow_const (-s)).ennreal_ofReal
  have hu : ∫⁻ x in S, ⨆ N, F N x ∂μ < ⊤ := by
    rw [lintegral_iSup hm (fun _ _ h x => ENNReal.ofReal_le_ofReal (truncated_mono hs.le h _))]
    refine lt_of_le_of_lt (iSup_le fun n => ?_)
      (ENNReal.ofReal_lt_top (r := μ.real S + (exp s - 1) * B))
    unfold F
    rw [← ofReal_integral_eq_lintegral_ofReal (truncated_integrable hf hk hs.le n)
      (Eventually.of_forall fun _ => (truncated_pos _ _ _).le)]
    exact ENNReal.ofReal_le_ofReal ((finite_bounds hf hk hs.le n).1.trans
      (add_le_add_right (mul_le_mul_of_nonneg_left (hb n) hp.le) _))
  have he : ∀ᵐ x ∂μ.restrict S, 0 < K x := by
    filter_upwards [ae_lt_top (.iSup hm) hu.ne] with x hx
    refine lt_of_not_ge fun h => hx.not_ge ?_
    have ht := ENNReal.tendsto_ofReal_atTop.comp
      (tendsto_exp_atTop.comp (tendsto_natCast_atTop_atTop.const_mul_atTop hs))
    refine le_of_tendsto' ht fun n => ?_
    refine le_iSup_of_le n ?_
    unfold F
    rw [truncated_sat s (h.trans (radius_pos n).le)]
    exact le_rfl
  refine ⟨he, (hk.pow_const _).aestronglyMeasurable, ?_⟩
  rw [hasFiniteIntegral_iff_ofReal (he.mono fun _ h => (rpow_pos_of_pos h _).le)]
  refine lt_of_le_of_lt (lintegral_mono_ae ?_) hu
  filter_upwards [he] with x hx
  obtain ⟨N, hn⟩ := ((tendsto_nhdsWithin_iff.mp radius_limit).1.eventually_lt_const
    (lt_min one_pos hx)).exists
  refine le_iSup_of_le N (ENNReal.ofReal_le_ofReal ?_)
  rw [truncated, max_eq_right hn.le]
  exact rpow_le_rpow_of_nonpos (lt_min one_pos hx) (min_le_right _ _) (neg_nonpos.mpr hs.le)

/-! ## The ideals of continuous observables -/

variable [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X]

/-- Local assumptions. The prior only needs finite mass on S. -/
structure Region (μ : Measure X) (S : Set X) (K : X → ℝ) : Prop where
  compact : IsCompact S
  finite : μ S ≠ ⊤
  measurable : Measurable K

namespace Region

variable (R : Region μ S K)

def square (f : C(X, ℝ)) (x : X) := f x ^ 2

omit [T2Space X] in
theorem square_measurable (f : C(X, ℝ)) : Measurable (square f) :=
  (f.continuous.pow 2).measurable

include R in
theorem finite_square (f : C(X, ℝ)) : weightedPrior μ (square f) S ≠ ⊤ := by
  obtain ⟨C, hC⟩ := R.compact.bddAbove_image (f.continuous.pow 2).continuousOn
  exact weightedPrior_finite R.compact.measurableSet R.finite (c := C)
    fun x hx => hC ⟨x, hx, rfl⟩

include R in
theorem integral_square (f : C(X, ℝ)) {U : Set X} (hu : U ⊆ S) :
    IntegrableOn (square f) U μ := by
  obtain ⟨C, hC⟩ := R.compact.exists_bound_of_continuousOn (f.continuous.pow 2).continuousOn
  exact (Measure.integrableOn_of_bounded R.finite (square_measurable f).aestronglyMeasurable
    (M := C) ((ae_restrict_mem R.compact.measurableSet).mono hC)).mono_set hu

include R in
theorem mass (f : C(X, ℝ)) (r : ℝ) :
    sublevelVol (weightedPrior μ (square f)) S K r =
    ∫ x in S ∩ {x | K x ≤ r}, square f x ∂μ := by
  have hm := R.compact.measurableSet.inter (measurableSet_le R.measurable
    (measurable_const (a := r)))
  have h := setIntegral_withDensity_eq_setIntegral_toReal_smul (μ := μ)
    (square_measurable f).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)
    (fun _ => (1 : ℝ)) hm
  rw [setIntegral_const, smul_eq_mul, mul_one] at h
  simp only [square, smul_eq_mul, mul_one, ENNReal.toReal_ofReal (sq_nonneg _)] at h
  exact h

include R in
private theorem add_mass (f g : C(X, ℝ)) (r : ℝ) :
    sublevelVol (weightedPrior μ (square (f + g))) S K r ≤
      2 * (sublevelVol (weightedPrior μ (square f)) S K r +
        sublevelVol (weightedPrior μ (square g)) S K r) := by
  rw [R.mass, R.mass, R.mass]
  have hi (u : C(X, ℝ)) := R.integral_square u (U := S ∩ {x | K x ≤ r}) inter_subset_left
  rw [← integral_add (hi f) (hi g), ← integral_const_mul]
  refine integral_mono (hi _) (((hi f).add (hi g)).const_mul _) fun x => ?_
  simp only [square, ContinuousMap.add_apply]
  nlinarith [sq_nonneg (f x - g x)]

include R in
private theorem mul_mass (f g : C(X, ℝ)) {C : ℝ} (h : ∀ x ∈ S, square f x ≤ C) (r : ℝ) :
    sublevelVol (weightedPrior μ (square (f * g))) S K r ≤
      C * sublevelVol (weightedPrior μ (square g)) S K r := by
  rw [R.mass, R.mass, ← integral_const_mul]
  refine setIntegral_mono_on (R.integral_square _ inter_subset_left)
    ((R.integral_square _ inter_subset_left).const_mul _)
    (R.compact.measurableSet.inter (measurableSet_le R.measurable measurable_const)) ?_
  intro x hx
  rw [square, ContinuousMap.mul_apply, mul_pow]
  exact mul_le_mul_of_nonneg_right (h x hx.1) (sq_nonneg _)

/-- At each pair of exponents the observables affordable at every
resolution form an ideal in the full ring of continuous functions. -/
def ideal (s t : ℝ) : Ideal C(X, ℝ) where
  carrier := {f | Bounded (weightedPrior μ (square f)) S K s t}
  zero_mem' := by
    refine ⟨0, fun N => ?_⟩
    simp [bill, R.mass, square]
  add_mem' := by
    rintro f g ⟨A, ha⟩ ⟨B, hb⟩
    refine ⟨2 * (A + B), fun N => le_trans ?_ (mul_le_mul_of_nonneg_left
      (add_le_add (ha N) (hb N)) zero_le_two)⟩
    rw [bill, bill, bill, ← Finset.sum_add_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [← mul_add, mul_left_comm]
    exact mul_le_mul_of_nonneg_left (R.add_mass _ _ _) (weight_nonneg _ _ _)
  smul_mem' := by
    rintro f g ⟨B, hb⟩
    obtain ⟨C, hC⟩ := R.compact.bddAbove_image (f.continuous.pow 2).continuousOn
    have hc (x) (hx : x ∈ S) : square f x ≤ max C 0 :=
      le_trans (hC ⟨x, hx, rfl⟩) (le_max_left _ _)
    refine ⟨max C 0 * B, fun N => le_trans ?_ (mul_le_mul_of_nonneg_left
      (hb N) (le_max_right C 0))⟩
    rw [bill, bill, Finset.mul_sum]
    refine Finset.sum_le_sum fun n _ => ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (R.mul_mass f g hc _) (weight_nonneg _ _ _)

theorem mem_iff (f : C(X, ℝ)) :
    f ∈ R.ideal s t ↔ Bounded (weightedPrior μ (square f)) S K s t := Iff.rfl

theorem top_iff : R.ideal s t = ⊤ ↔ Bounded μ S K s t := by
  rw [Ideal.eq_top_iff_one, R.mem_iff]
  have he : weightedPrior μ (square (1 : C(X, ℝ))) = μ := by
    unfold weightedPrior
    convert withDensity_one (μ := μ) using 2
    ext x
    simp [square]
  rw [he]

theorem mem_iff_moment (f : C(X, ℝ)) (hs : 0 < s) :
    f ∈ R.ideal s 0 ↔
      (∀ᵐ x ∂μ.restrict S, f x ≠ 0 → 0 < K x) ∧
      IntegrableOn (fun x => K x ^ (-s) * f x ^ 2) S μ := by
  rw [R.mem_iff, ← moment_iff (R.finite_square f) R.measurable hs, Moment, IntegrableOn,
    weightedPrior, restrict_withDensity R.compact.measurableSet,
    ae_withDensity_iff (square_measurable f).ennreal_ofReal,
    integrable_withDensity_iff (square_measurable f).ennreal_ofReal
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp [square, ENNReal.toReal_ofReal (sq_nonneg _), IntegrableOn,
    ENNReal.ofReal_eq_zero, le_iff_eq_or_lt, not_lt_of_ge (sq_nonneg _)]

end Region

variable {a b : ℝ}

/-- A smaller exponential coefficient absorbs every logarithmic
correction. At the same power only the log weight matters. -/
theorem weight_le (ha : a < s ∨ a = s ∧ t ≤ b) :
    ∀ᶠ n in atTop, weight a b n ≤ weight s t n := by
  rcases ha with h'|⟨rfl, h'⟩
  · have hd := decay (t - b) (sub_neg.mpr h')
    filter_upwards [hd.eventually_lt_const one_pos, eventually_gt_atTop 0] with n hn hn'
    have hp : 0 < (n : ℝ) := by positivity
    refine le_trans ?_ ((mul_le_of_le_one_left (weight_nonneg s t n) hn.le))
    rw [weight, weight, mul_mul_mul_comm, ← exp_add, ← rpow_add hp]
    ring_nf
    exact le_rfl
  filter_upwards [eventually_ge_atTop 1] with n hn
  exact mul_le_mul_of_nonneg_left
    (rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : 1 ≤ (n : ℝ)) (neg_le_neg h'))
    (exp_pos _).le

theorem weight_order :
    weight a b =O[atTop] weight s t ↔ a < s ∨ a = s ∧ t ≤ b := by
  constructor
  · intro h
    by_contra hn
    have hl : -a < -s ∨ -a = -s ∧ 1 - t < 1 - b := by
      rcases lt_trichotomy a s with hl|he|hg
      · exact (hn (.inl hl)).elim
      · have ht := lt_of_not_ge fun ht => hn (.inr ⟨he, ht⟩)
        exact .inr ⟨congrArg Neg.neg he, by linarith⟩
      exact .inl (neg_lt_neg hg)
    obtain ⟨C, _, hc⟩ := h.exists_pos
    obtain ⟨n, hx, hy, hp⟩ := (hc.bound.and
      (((tendsto_llcScale_div_atTop hl).comp radius_limit).eventually_gt_atTop C |>.and
        (eventually_gt_atTop 0))).exists
    have he (x y : ℝ) : llcScale (-x) (1 - y) (radius n) = weight x y n := by
      rw [llcScale_eq_comp (radius_pos _), weight, radius, log_exp, neg_neg, neg_neg,
        show 1 - y - 1 = -y by ring]
    rw [Function.comp_apply, he, he, lt_div_iff₀ (by unfold weight; positivity)] at hy
    rw [norm_of_nonneg (weight_nonneg ..), norm_of_nonneg (weight_nonneg ..)] at hx
    exact hy.not_ge hx
  intro h
  refine IsBigO.of_bound 1 ?_
  filter_upwards [weight_le h] with n hn
  rwa [norm_of_nonneg (weight_nonneg ..), norm_of_nonneg (weight_nonneg ..), one_mul]

omit [TopologicalSpace X] [T2Space X] [OpensMeasurableSpace X] in
theorem Bounded.weaken (h : Bounded μ S K s t) (ha : a < s ∨ a = s ∧ t ≤ b) :
    Bounded μ S K a b := by
  rw [bounded_iff] at h ⊢
  refine Summable.of_norm_bounded_eventually h ?_
  rw [Nat.cofinite_eq_atTop]
  filter_upwards [weight_le ha] with n hn
  have hv := sublevelVol_nonneg μ S K (radius n)
  rw [norm_of_nonneg (mul_nonneg (weight_nonneg _ _ _) hv)]
  exact mul_le_mul_of_nonneg_right hn hv

namespace Region

variable (R : Region μ S K)

theorem filtration {a b : ℝ} (h : a < s ∨ a = s ∧ t ≤ b) :
    R.ideal s t ≤ R.ideal a b := fun _ hf => Bounded.weaken hf h

theorem inclusion (T : Region μ S L) (h : ∀ x ∈ S, L x ≤ K x) (s t : ℝ) :
    T.ideal s t ≤ R.ideal s t := fun f hf => Bounded.mono hf (R.finite_square f) h

/-- In the analytic range (m ≥ 1) the first proper ideal is
at s = λ, t = 0. At s = λ the ideal becomes the whole ring
exactly for logarithmic denominators of order greater than m. -/
theorem top_threshold (h : HasLLCExponentsOn μ S K l m) :
    R.ideal s t = ⊤ ↔ s < l ∨ s = l ∧ m < t :=
  R.top_iff.trans (threshold h)

/-- Every power of the loss supplies an explicit witness at a
later jump. This statement allows arbitrary real multiplicities. -/
theorem power_iff {F : C(X, ℝ)} (hF : ∀ x, F x = K x) (h : HasLLCExponentsOn μ S K l m)
    (hl : 0 < l) (hn : ∀ x ∈ S, 0 ≤ K x) (k : ℕ) :
    F ^ k ∈ R.ideal s t ↔ s < l + 2 * k ∨ s = l + 2 * k ∧ m < t := by
  have he : square (F ^ k) = fun x => K x ^ (2 * (k : ℝ)) := by
    funext x
    rw [square, ContinuousMap.pow_apply, hF, ← pow_mul,
      show 2 * (k : ℝ) = ↑(k * 2 : ℕ) by push_cast; ring, rpow_natCast]
  rw [R.mem_iff, he, threshold (weightedPrior_loss_power h hl R.compact.measurableSet
    R.finite R.measurable hn (show 0 ≤ 2 * (k : ℝ) by positivity))]

/-- Both a strict power jump and its sharp logarithmic endpoint
are witnessed by the same continuous observable. -/
theorem jump {F : C(X, ℝ)} (hF : ∀ x, F x = K x) (h : HasLLCExponentsOn μ S K l m)
    (hl : 0 < l) (hn : ∀ x ∈ S, 0 ≤ K x) (k : ℕ) {t : ℝ} (ht : m < t) :
    R.ideal (l + 2 * k) m < R.ideal (l + 2 * k) t := by
  apply lt_of_le_not_ge (R.filtration (.inr ⟨rfl, ht.le⟩))
  intro hh
  have hc := hh ((R.power_iff hF h hl hn k).mpr (.inr ⟨rfl, ht⟩))
  simp [R.power_iff hF h hl hn k] at hc

end Region

end Rati.SLT.Sublevel
