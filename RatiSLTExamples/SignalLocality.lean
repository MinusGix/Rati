/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.SignalScales
import RatiSLTExamples.HistoryVisibility

/-!
# Local evidence around a true signal and speed

A polynomial lower bound on the prior in the observable coordinates
suffices. The prior may correlate the two coordinates, put mass on an
endpoint, or include other variables that do not affect observations.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages.SpeedBand

open Filter MeasureTheory Set BinaryEvidence
open scoped Topology

def path (x b : ℝ) (i : ℕ) := decay b (i + 1) * x

def near {W : Type*} (f α : W → ℝ) (x b r : ℝ) :=
  {w | |f w - x| ≤ r ∧ |α w - b| ≤ r}

/-- A constant in the mass bound can be absorbed by increasing p. -/
def Thick {W : Type*} [MeasurableSpace W] (μ : Measure W) (f α : W → ℝ) (x b : ℝ) :=
  ∃ p : ℕ, ∀ᶠ r in 𝓝[>] (0 : ℝ), r ^ p ≤ μ.real (near f α x b r)

variable {x b : ℝ} {n : ℕ} {W : Type*} {f α : W → ℝ}

private theorem rescale_bound {t y z d : ℝ} (ht : 8 ≤ t) (hy : |y| ≤ 1)
    (hu : |y - z| ≤ 1 / t ^ 2) (hd : |d| ≤ 8 / t) :
    |Real.exp d * y - z| ≤ 17 / t := by
  have hp : 0 < t := by linarith
  have he := Real.abs_exp_sub_one_le (hd.trans ((div_le_one hp).mpr ht))
  rw [show Real.exp d * y - z = (Real.exp d - 1) * y + (y - z) by ring]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul]
  have hw := (mul_le_of_le_one_right (abs_nonneg _) hy).trans he
  have hi := one_div_le_one_div_of_le hp (by nlinarith : t ≤ t^2)
  exact (add_le_add (hw.trans (mul_le_mul_of_nonneg_left hd (by norm_num)))
    (hu.trans hi)).trans_eq (by ring)

theorem Valid.local_distance (h : Valid b n) (hi : 12000 ≤ info b n)
    {w : W} (hf : |f w| ≤ 1) (hw : w ∈ near f α x b (1 / info b n ^ 2)) :
    distanceSq (path x b) (sequence f α) (2 * n) w ≤ 1 := by
  have hp := h.ip
  have he (i : Fin (2 * n)) :
      |Real.log (↑(i.val + 1) : ℝ) * (b - α w)| ≤ 8 / info b n := by
    have hl := (Real.log_le_log (by positivity : 0 < (↑(i.val + 1) : ℝ))
      (by exact_mod_cast i.isLt : (↑(i.val + 1) : ℝ) ≤ ↑(2 * n))).trans h.log_double
    have h₀ := Real.log_nonneg (by exact_mod_cast Nat.succ_pos i.val :
      (1 : ℝ) ≤ ↑(i.val + 1))
    rw [abs_mul, abs_of_nonneg h₀, abs_sub_comm]
    exact (mul_le_mul (by linarith only [hl, h.log_le_info] :
        Real.log (↑(i.val + 1) : ℝ) ≤ 8 * info b n)
      hw.2 (abs_nonneg _) (by positivity)).trans_eq (by field_simp)
  have hm : n ≤ 2 * n := by omega
  have hs : endpointStrength b (2 * n) ≤ 40 * info b n :=
    (h.next hm).info_upper.trans (by linarith only [h.info_double (m := 2*n) ⟨hm, le_rfl⟩])
  calc
    _ ≤ endpointStrength b (2 * n) * (17 / info b n) ^ 2 := by
      unfold endpointStrength distanceSq strength
      rw [Finset.sum_mul]
      refine Finset.sum_le_sum fun i _ => ?_
      change (predictor (2 * n) (f w, α w) i - cumulative (decay b) (2 * n) i * x) ^ 2 ≤ _
      rw [predictor_at b, ← mul_sub, mul_pow, Real.rpow_def_of_pos (by positivity)]
      exact mul_le_mul_of_nonneg_left (sq_le_sq' (abs_le.mp
        (rescale_bound (by linarith only [hi]) hf hw.1 (he i))).1 (abs_le.mp
        (rescale_bound (by linarith only [hi]) hf hw.1 (he i))).2) (sq_nonneg _)
    _ ≤ 40 * info b n * (17 / info b n) ^ 2 :=
      mul_le_mul_of_nonneg_right hs (sq_nonneg _)
    _ ≤ 1 := by field_simp; linarith

variable [MeasurableSpace W] {μ : Measure W} [IsFiniteMeasure μ]

theorem measurable_near (hf : Measurable f) (ha : Measurable α) (x b r : ℝ) :
    MeasurableSet (near f α x b r) :=
  (measurableSet_le (hf.sub measurable_const).abs measurable_const).inter
    (measurableSet_le (ha.sub measurable_const).abs measurable_const)

theorem radius_zero (hb : b ∈ Icc 0 (1 / 2)) :
    Tendsto (fun n => 1 / info b n ^ 2) atTop (𝓝[>] 0) := by
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp (info_atTop hb)
  simpa only [Function.comp_def, one_div] using tendsto_inv_atTop_nhdsGT_zero.comp ht

theorem Thick.measure_pos (ht : Thick μ f α x b) : 0 < μ.real univ := by
  obtain ⟨p, hp⟩ := ht
  obtain ⟨r, hr, hu⟩ := (hp.and self_mem_nhdsWithin).exists
  have hr' : 0 < r := hu
  exact lt_of_lt_of_le (by positivity : 0 < r ^ p) (hr.trans (measureReal_mono (subset_univ _)))

theorem Thick.local (ht : Thick μ f α x b) (hb : b ∈ Icc 0 (1 / 2))
    (hf : Measurable f) (ha : Measurable α) (hu : ∀ᵐ w ∂μ, |f w| ≤ 1) :
    ∃ p : ℝ, 0 < p ∧ ∀ᶠ n in atTop,
      Real.exp (-(p * Real.log (info b n))) ≤
        locality μ (path x b) (sequence f α) (2 * n) := by
  obtain ⟨p, hp⟩ := ht
  refine ⟨2 * p + 1, by positivity, ?_⟩
  filter_upwards [(radius_zero hb).eventually hp, eventually_valid hb,
    (info_atTop hb).eventually (eventually_ge_atTop 12000),
    (Real.tendsto_log_atTop.comp (info_atTop hb)).eventually (eventually_ge_atTop 1)]
    with n hn hv hi hl
  let S := near f α x b (1 / info b n ^ 2)
  let L := taper (path x b) (sequence f α) (2 * n)
  have hs : MeasurableSet S := measurable_near hf ha x b _
  have hL : Integrable L μ := taper_integrable _ (sequence_measurable hf ha) _
  have hn' : (1 / info b n ^ 2) ^ p ≤ μ.real S := hn
  have hl' : 1 ≤ Real.log (info b n) := hl
  calc
    _ ≤ (1 / info b n ^ 2) ^ p * Real.exp (-1) := by
      rw [one_div, ← Real.exp_log hv.ip, ← Real.exp_nat_mul, ← Real.exp_neg,
        ← Real.exp_nat_mul, ← Real.exp_add, Real.log_exp, Real.exp_le_exp, Nat.cast_ofNat]
      linarith
    _ ≤ μ.real S * Real.exp (-1) := mul_le_mul_of_nonneg_right hn' (Real.exp_pos _).le
    _ = ∫ _ in S, Real.exp (-1) ∂μ := by rw [setIntegral_const, smul_eq_mul]
    _ ≤ ∫ w in S, L w ∂μ := by
      refine integral_mono_ae (integrable_const _) hL.integrableOn ?_
      filter_upwards [ae_restrict_mem hs, ae_restrict_of_ae hu] with w hw hw'
      exact Real.exp_le_exp.mpr (neg_le_neg (hv.local_distance hi hw' hw))
    _ ≤ _ := setIntegral_le_integral hL (Eventually.of_forall fun _ => (Real.exp_pos _).le)

end Rati.SLT.DiscountProbe.Ages.SpeedBand
