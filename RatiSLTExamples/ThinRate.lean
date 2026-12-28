/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ThinSpeed

/-!
# A stretched exponential in the logarithm of the sample size

The inverse Laplace equivalent makes the moment ratio explicit. The
posterior recovers zero, even though every neighborhood of the critical
exponent has positive probability.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed.Thin

open MeasureTheory Filter Set InverseLaplace SingularLearningTheory
open scoped Topology

def rate (n : ℕ) :=
  Real.exp (-((Real.sqrt 6 - Real.sqrt 2) * Real.sqrt (Real.log n)))

theorem rate_pos (n : ℕ) : 0 < rate n := Real.exp_pos _

theorem rate_zero : Tendsto rate atTop (𝓝 0) := by
  have h := Real.sqrt_lt_sqrt (by norm_num : (0 : ℝ) ≤ 2) (by norm_num : (2 : ℝ) < 6)
  have ht := Real.tendsto_sqrt_atTop.comp
    (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
  exact Real.tendsto_exp_atBot.comp
    (tendsto_neg_atTop_atBot.comp (ht.const_mul_atTop (sub_pos.mpr h)))

variable {n k : ℕ}

theorem center_atTop (hk : 0 < k) : Tendsto (center k) atTop atTop := by
  have hl := Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ))
  exact Real.tendsto_sqrt_atTop.comp
    ((hl.const_mul_atTop (by positivity : (0 : ℝ) < k)).atTop_div_const (by norm_num : (0:ℝ) < 2))

theorem moment_limit (hk : 0 < k) :
    Tendsto (fun n => moment prior k n /
      (Real.sqrt (center k n) * Real.exp (1 - 2 * center k n)))
      atTop (𝓝 (Real.sqrt Real.pi)) := by
  refine (transform_limit.comp (center_atTop hk)).congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [moment_eq hn]
  rfl

theorem relative_center (n : ℕ) :
    center 3 n = Real.sqrt 3 * center 1 n := by
  unfold center
  push_cast
  rw [one_mul, mul_div_assoc, Real.sqrt_mul (by norm_num)]

theorem rate_eq (n : ℕ) : rate n =
    Real.exp (1 - 2 * center 3 n) / Real.exp (1 - 2 * center 1 n) := by
  have he (k : ℕ) : 2 * center k n = Real.sqrt (2 * k) * Real.sqrt (Real.log n) := by
    unfold center
    rw [← Real.sqrt_mul (by positivity)]
    rw [show (2 : ℝ) = Real.sqrt 4 by norm_num, ← Real.sqrt_mul (by norm_num)]
    congr 1
    norm_num
    ring
  rw [rate, ← Real.exp_sub, he, he]
  push_cast
  rw [show (2 : ℝ) * 3 = 6 by norm_num, mul_one]
  congr 1
  ring

/-- Exact leading constant for the deterministic ratio. -/
theorem ratio_limit :
    Tendsto (fun n => zeroRate prior n / rate n) atTop (𝓝 (Real.sqrt (Real.sqrt 3))) := by
  have hp : 0 < Real.sqrt Real.pi := by positivity
  have h := ((moment_limit (by decide : 0 < 3)).div (moment_limit (by decide : 0 < 1))
    hp.ne').const_mul (Real.sqrt (Real.sqrt 3))
  rw [div_self hp.ne', mul_one] at h
  refine h.congr' ?_
  filter_upwards [eventually_gt_atTop 1] with n hn
  have h₁ : 0 < center 1 n :=
    Real.sqrt_pos_of_pos (by have := Real.log_pos (by exact_mod_cast hn : (1 : ℝ) < n)
                             positivity)
  have h₂ := moment_pos prior (by omega : 1 ≤ n) 1
  rw [Pi.div_apply, zeroRate, rate_eq, relative_center, Real.sqrt_mul (by positivity)]
  field_simp

theorem no_exponents (l m : ℝ) :
    ¬ HasLLCExponentsOn prior univ (speedGap (1 / 2)) l m := by
  intro h
  obtain ⟨c, hc, _, _, ht⟩ :=
    zeroRate_bounds le_rfl (Eventually.of_forall fun _ => min_le_right _ _) h
  have hr : Tendsto (zeroRate prior) atTop (𝓝 0) := by
    have hh := ratio_limit.mul rate_zero
    rw [mul_zero] at hh
    exact hh.congr fun n => div_mul_cancel₀ _ (rate_pos n).ne'
  obtain ⟨n, hn, hlt⟩ := (ht.and (hr.eventually (gt_mem_nhds hc))).exists
  rw [width_weak le_rfl, one_pow, mul_one] at hn
  exact hlt.not_ge hn.1

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ∀ n, Fin n → Ω → Bool}

theorem posterior_rate (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) :
    HasRateInProbability P (fun n ω => squareCost prior n (fun i => X n i ω)) rate := by
  let c := Real.sqrt (Real.sqrt 3)
  have hc : 0 < c := by unfold c; positivity
  refine (zero_rate prior_nonneg hX).of_comparable (half_pos hc) (by positivity : 0 < 2 * c) ?_
  have hl := ratio_limit.eventually (lt_mem_nhds (half_lt_self hc))
  have hu := ratio_limit.eventually (gt_mem_nhds (show c < 2 * c by linarith))
  filter_upwards [hl, hu] with n h₁ h₂
  exact ⟨(lt_div_iff₀ (rate_pos n)).mp h₁ |>.le, (div_lt_iff₀ (rate_pos n)).mp h₂ |>.le⟩

theorem consistent (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) :
    TendstoInMeasure P (fun n ω => squareCost prior n (fun i => X n i ω)) atTop (fun _ => 0) :=
  ((posterior_rate hX).tendstoInMeasure_zero_iff
    (Eventually.of_forall fun n => (rate_pos n).le)).mpr rate_zero

end Rati.SLT.DiscountProbe.UnknownSpeed.Thin
