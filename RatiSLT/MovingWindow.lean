/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeScale
import RatiSLT.VolumeConstant

/-! # Moving prior odds and the loss scale at a true atom

Measure the atom in units of the usual concentration volume at time T.
If its size U in those units diverges and log U = o(T), the new loss scale
is 1/J = log U / T. Replacing T by J in the volume changes the relative
size of the atom by less than every positive power of U.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {T R U J : ℕ → ℝ} {l m a b : ℝ}

/-- R is unnormalized atom mass, with a fixed alternative prior. -/
structure Window (l m : ℝ) (T R U J : ℕ → ℝ) : Prop where
  grows : Tendsto U atTop atTop
  narrows : Tendsto J atTop atTop
  clock : ∀ᶠ n in atTop, T n = J n * Real.log (U n)
  odds : ∀ᶠ n in atTop, R n = U n * laplaceScale l m (T n)

namespace Window

theorem of_ratio (ht : Tendsto T atTop atTop) (hu : Tendsto U atTop atTop)
    (hr : ∀ᶠ n in atTop, U n = R n / laplaceScale l m (T n))
    (ho : Tendsto (fun n => Real.log (U n) / T n) atTop (𝓝 0)) :
    Window l m T R U (fun n => T n / Real.log (U n)) := by
  have hp := hu.eventually (eventually_gt_atTop (1 : ℝ))
  have hv : Tendsto (fun n => Real.log (U n) / T n) atTop (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨ho, ?_⟩
    filter_upwards [hp, ht.eventually (eventually_gt_atTop 0)] with n hn ht'
    exact div_pos (Real.log_pos hn) ht'
  refine ⟨hu, (tendsto_inv_nhdsGT_zero.comp hv).congr (fun n => inv_div ..), ?_, ?_⟩
  · exact hp.mono fun n hn => (div_mul_cancel₀ _ (Real.log_pos hn).ne').symm
  filter_upwards [hr, ht.eventually (eventually_gt_atTop 1)] with n hn ht'
  exact ((eq_div_iff (laplaceScale_pos ht').ne').mp hn).symm

variable (h : Window l m T R U J)
include h

theorem basic : ∀ᶠ n in atTop, 1 < U n ∧ 1 < J n ∧ 1 < T n ∧ 0 < R n := by
  filter_upwards [h.clock, h.odds, h.grows.eventually (eventually_gt_atTop 1),
    h.narrows.eventually (eventually_gt_atTop 1),
    (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_gt_atTop 1)]
    with n ht hr hu hj hh
  have hp : 1 < T n := ht.symm ▸ one_lt_mul_of_lt_of_le hj (le_of_lt hh)
  exact ⟨hu, hj, hp, hr.symm ▸ mul_pos (zero_lt_one.trans hu) (laplaceScale_pos hp)⟩

private theorem shift (hl : 0 < l) : ∀ᶠ n in atTop,
    laplaceScale l m (J n) / Real.log (U n) ^ (3 * l / 2) ≤ laplaceScale l m (T n) ∧
    laplaceScale l m (T n) ≤ laplaceScale l m (J n) := by
  filter_upwards [h.clock, h.narrows.eventually (laplaceScale_shift (m := m) hl),
    (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1),
    h.basic] with n ht hh hu hb
  change 1 ≤ Real.log (U n) at hu
  have hp := zero_lt_one.trans_le hu
  have he := Real.log_nonneg hu
  obtain ⟨h₁, h₂⟩ := hh _ he
  rw [Real.exp_log hp, ← ht, neg_mul, Real.exp_neg, mul_comm (3 * l / 2),
    ← Real.rpow_def_of_pos hp, ← div_eq_mul_inv] at h₁
  rw [Real.exp_log hp, ← ht] at h₂
  exact ⟨h₁, h₂.trans (mul_le_of_le_one_right (laplaceScale_pos hb.2.1).le
    (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) he)))⟩

theorem inner_rate (hl : 0 < l) (hb : b < 1) :
    Tendsto (fun n => U n ^ b * laplaceScale l m (J n) / R n) atTop (𝓝 0) := by
  have hv := (isLittleO_log_rpow_rpow_atTop (3 * l / 2)
    (sub_pos.mpr hb)).tendsto_div_nhds_zero.comp h.grows
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
  · filter_upwards [h.basic] with n hn
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hn.1).le _)
      (laplaceScale_pos hn.2.1).le) hn.2.2.2.le
  filter_upwards [h.basic, h.shift hl, h.odds] with n hn hh hr
  have hp := zero_lt_one.trans hn.1
  have hq := Real.log_pos hn.1
  have hu := laplaceScale_pos (lam := l) (theta := m) hn.2.1
  simp only [Function.comp_apply]
  rw [hr, Real.rpow_sub hp, Real.rpow_one]
  refine (div_le_div_of_nonneg_left (by positivity) (by positivity)
    (mul_le_mul_of_nonneg_left hh.1 hp.le)).trans_eq ?_
  field_simp

theorem outer_rate (hl : 0 < l) (ha : 1 < a) :
    Tendsto (fun n => U n ^ (-a) * R n / laplaceScale l m (J n)) atTop (𝓝 0) := by
  have hv := (tendsto_rpow_neg_atTop (sub_pos.mpr ha)).comp h.grows
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hv ?_ ?_
  · filter_upwards [h.basic] with n hn
    exact div_nonneg (mul_nonneg (Real.rpow_nonneg (zero_lt_one.trans hn.1).le _)
      hn.2.2.2.le) (laplaceScale_pos hn.2.1).le
  filter_upwards [h.basic, h.shift hl, h.odds] with n hn hh hr
  have hp := zero_lt_one.trans hn.1
  have hu := laplaceScale_pos (lam := l) (theta := m) hn.2.1
  simp only [Function.comp_apply]
  rw [hr, neg_sub, Real.rpow_sub hp, Real.rpow_one, Real.rpow_neg hp.le]
  refine (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left hh.2 hp.le) (by positivity)) hu.le).trans_eq ?_
  field_simp

end Window
variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {K : W → ℝ} {c r j : ℝ}

theorem window_volume (h : HasLLCOn μ S K l m c) (ha : 0 < a) :
    Tendsto (fun j : ℝ => sublevelVol μ S K (a / j) / laplaceScale l m j)
      atTop (𝓝 (c * a ^ l)) := by
  refine ((volume_dilation h ha).comp tendsto_inv_atTop_nhdsGT_zero).congr' ?_
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with j hj
  rw [laplaceScale_eq_llcScale_inv hj, div_eq_inv_mul a]
  rfl

theorem window_bound (h : HasLLCExponentsOn μ S K l m)
    (hS : MeasurableSet S) (hf : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (a : ℝ) :
    ∃ B > (0 : ℝ), ∀ j ≥ (2 : ℝ), sublevelVol μ S K (a / j) ≤ B * laplaceScale l m j := by
  obtain ⟨_, _, b, hb, ht⟩ := uniform_laplace_bounds h hS hf hK h₀
  refine ⟨Real.exp a * b, by positivity, fun j hj => ?_⟩
  have hp : 0 < j := by linarith
  have he : IntegrableOn (fun w => Real.exp (-(j * K w))) S μ := by
    refine (integrableOn_const (C := (1 : ℝ)) hf).mono' (by fun_prop) ?_
    filter_upwards [ae_restrict_mem hS] with w hw
    rw [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff]
    exact neg_nonpos.mpr (mul_nonneg hp.le (h₀ w hw))
  rw [mul_assoc, mul_comm (Real.exp a), ← div_le_iff₀ (Real.exp_pos _)]
  refine le_trans ?_ (ht j hj).2
  let A := S ∩ {w | K w ≤ a / j}
  have hA : MeasurableSet A := hS.inter (measurableSet_le hK measurable_const)
  have hn : μ A ≠ ⊤ := measure_ne_top_of_subset inter_subset_left hf
  have hl : sublevelVol μ S K (a / j) / Real.exp a = ∫ _ in A, Real.exp (-a) ∂μ := by
    rw [setIntegral_const, smul_eq_mul, Real.exp_neg, div_eq_mul_inv]
    rfl
  rw [hl]
  refine le_trans (setIntegral_mono_on (integrableOn_const hn)
    (he.mono_set inter_subset_left) hA ?_) (setIntegral_mono_set he
      (ae_of_all _ fun _ => (Real.exp_pos _).le) (ae_of_all _ fun _ => @inter_subset_left _ _ _ _))
  exact fun w hw => Real.exp_le_exp.mpr (neg_le_neg ((mul_comm _ _).trans_le
    ((le_div_iff₀ hp).mp hw.2)))

theorem window_factor (hj : 0 < j) (l m r : ℝ) :
    laplaceScale (l + r) m j = j ^ (-r) * laplaceScale l m j := by
  rw [laplaceScale, laplaceScale, neg_add, Real.rpow_add hj]
  ring

end Rati.SLT.Spike
