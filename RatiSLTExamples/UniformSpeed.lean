/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ZeroMixture

/-!
# A uniform speed prior and its upper endpoint

Even if the true reward is zero, the endpoint of the learner's
speed interval matters. For b ≤ 1/2 the moment ratio has a closed
form. Including speeds arbitrarily close to 1/2 prevents recovery.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {a b : ℝ} {n k : ℕ}

def uniformSpeed (_hab : a < b) : Measure ℝ := cond volume (Icc a b)

instance (hab : a < b) : IsProbabilityMeasure (uniformSpeed hab) :=
  cond_isProbabilityMeasure_of_finite
    (by rw [Real.volume_Icc]; exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hab)).ne')
    (by simp [Real.volume_Icc])

theorem speed_mem (hab : a < b) : ∀ᵐ α ∂uniformSpeed hab, α ∈ Icc a b :=
  ae_cond_mem measurableSet_Icc

theorem speed_nonneg (hab : a < b) (ha : 0 ≤ a) : ∀ᵐ α ∂uniformSpeed hab, 0 ≤ α :=
  (speed_mem hab).mono fun _ h => ha.trans h.1

theorem speed_integral (hab : a < b) (f : ℝ → ℝ) :
    (∫ α, f α ∂uniformSpeed hab) = (∫ α in a..b, f α) / (b - a) := by
  rw [uniformSpeed, ProbabilityTheory.cond, integral_smul_measure, ENNReal.toReal_inv,
    Real.volume_Icc, ENNReal.toReal_ofReal (sub_nonneg.mpr hab.le), smul_eq_mul,
    integral_Icc_eq_integral_Ioc, intervalIntegral.integral_of_le hab.le, div_eq_inv_mul]

theorem speed_moment (hab : a < b) (hb : b ≤ 1 / 2) (hn : 1 < n) (hk : 0 < k) :
    moment (uniformSpeed hab) k n =
      (width n b ^ k - width n a ^ k) / (Real.log n * k) / (b - a) := by
  have hp : (1 : ℝ) < n := by exact_mod_cast hn
  have hp' := zero_lt_one.trans hp
  let F (x : ℝ) := (n : ℝ) ^ ((x - 1 / 2) * k)
  have he (x : ℝ) (hx : x ≤ 1 / 2) : F x = width n x ^ k := by
    unfold F
    rw [width_strong hx, Real.rpow_mul_natCast hp'.le]
  have hd (x : ℝ) (_ : x ∈ uIcc a b) : HasDerivAt F (Real.log n * k * F x) x := by
    simpa only [F, one_mul] using HasDerivAt.const_rpow hp'
      (((hasDerivAt_id' x).sub_const (1 / 2)).mul_const (k : ℝ))
  have hc : Continuous F := (Real.continuous_const_rpow hp'.ne').comp
    (by fun_prop : Continuous fun x : ℝ => (x - 1 / 2) * k)
  have ht := intervalIntegral.integral_eq_sub_of_hasDerivAt hd
    ((continuous_const.mul hc).intervalIntegrable _ _)
  rw [intervalIntegral.integral_const_mul, he b hb, he a (hab.le.trans hb)] at ht
  rw [moment, speed_integral, ← ht, mul_div_cancel_left₀ _ (mul_ne_zero
    (Real.log_pos hp).ne' (by positivity))]
  congr 1
  refine intervalIntegral.integral_congr fun x hx => (he x ?_).symm
  rw [uIcc_of_le hab.le] at hx
  exact hx.2.trans hb

theorem uniform_scale (hab : a < b) (hb : b ≤ 1 / 2) (hn : 1 < n) :
    zeroRate (uniformSpeed hab) n =
      (width n b ^ 2 + width n b * width n a + width n a ^ 2) / 3 := by
  have hp : (1 : ℝ) < n := by exact_mod_cast hn
  have hlog := Real.log_pos hp
  have hw : width n a < width n b := by
    rw [width_strong (hab.le.trans hb), width_strong hb]
    exact Real.rpow_lt_rpow_of_exponent_lt hp (by linarith)
  have he := sub_pos.mpr hw
  rw [zeroRate, speed_moment hab hb hn (by decide : 0 < 3),
    speed_moment hab hb hn (by decide : 0 < 1), div_div_div_cancel_right₀ (sub_pos.mpr hab).ne']
  push_cast
  rw [pow_one]
  field_simp
  ring

theorem uniform_bounds (hab : a < b) (hb : b ≤ 1 / 2) (hn : 1 < n) :
    1 / 3 * width n b ^ 2 ≤ zeroRate (uniformSpeed hab) n ∧
      zeroRate (uniformSpeed hab) n ≤ 1 * width n b ^ 2 := by
  constructor
  · rw [uniform_scale hab hb hn]
    have hw := width_pos (by omega : 1 ≤ n)
    linarith only [mul_pos (hw b) (hw a), sq_nonneg (width n a)]
  · rw [one_mul]
    exact zeroRate_le_of_upper ((speed_mem hab).mono fun _ h => h.2) (by omega)

theorem critical_scale (ha : a < 1 / 2) :
    Tendsto (zeroRate (uniformSpeed ha)) atTop (𝓝 (1 / 3)) := by
  have ht := width_zero ha
  have hl : Tendsto (fun n => (1 + width n a + width n a ^ 2) / 3) atTop (𝓝 (1 / 3)) := by
    simpa using (((tendsto_const_nhds (x := (1 : ℝ))).add ht).add (ht.pow 2)).div_const 3
  refine hl.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  rw [uniform_scale ha le_rfl hn, width_weak le_rfl, one_pow, one_mul]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ∀ n, Fin n → Ω → Bool}

theorem uniform_rate (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) :
    HasRateInProbability P
      (fun n ω => squareCost (uniformSpeed hab) n (fun i => X n i ω)) (fun n => width n b ^ 2) :=
  (zero_rate (speed_nonneg hab ha) hX).of_comparable (by norm_num : (0 : ℝ) < 1 / 3)
    zero_lt_one ((eventually_gt_atTop 1).mono fun _ hn => uniform_bounds hab hb hn)

theorem uniform_consistent_iff (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1 / 2)
    (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) :
    TendstoInMeasure P (fun n ω => squareCost (uniformSpeed hab) n (fun i => X n i ω))
      atTop (fun _ => 0) ↔ b < 1 / 2 := by
  rw [(uniform_rate ha hab hb hX).tendstoInMeasure_zero_iff
    (Eventually.of_forall fun _ => sq_nonneg _)]
  constructor
  · intro h
    by_contra! hc
    simp_rw [width_weak hc, one_pow] at h
    exact one_ne_zero (tendsto_nhds_unique tendsto_const_nhds h)
  · intro h
    simpa using (width_zero h).pow 2

end Rati.SLT.DiscountProbe.UnknownSpeed
