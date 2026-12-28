/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CalibrationRisk

/-!
# Exact consistency tests for a miscalibrated learner

In the interior the learner needs both growing information and negligible
mean score relative to that information. At an endpoint a sufficiently
large excess in the correct direction can replace growing information.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Calibration

open Filter BinaryRegression MeasureTheory
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {u : ℝ}

/-- Signed mean score in the learner's likelihood, divided by its
regularized information. -/
def scoreBias (d v : ι → ℝ) (u : ℝ) :=
  (drift v d - drift (fun i => d i * u) d) / size d

theorem response_of_interior {s : ℝ} (h : |fit d s| < 1) : response d (fit d s) = s := by
  rw [response_fit]
  apply clipped_middle
  refine abs_le.mpr ⟨le_of_not_gt ?_, le_of_not_gt ?_⟩
  · intro hs
    rw [fit_low d hs.le] at h
    norm_num at h
  · intro hs
    rw [fit_high d hs.le] at h
    norm_num at h

theorem excess_of_interior {s : ℝ} (h : |fit d s| < 1) : excess d s = 0 := by
  rw [excess_eq, ← response_fit, response_of_interior h, sub_self, abs_zero]

theorem distance_bound (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1) (s : ℝ) :
    |fit d s - u| ≤ |(s - response d u) / size d| / (2 * curvature) := by
  have hk := curvature_pos
  have ht := size_pos d
  have h := fit_difference hd s (response d u)
  rw [fit_response d hu] at h
  rw [abs_div, abs_of_pos ht, le_div_iff₀ (by positivity), le_div_iff₀ ht]
  linarith only [h]

theorem response_bound (hd : ∀ i, |d i| ≤ 1) (hu : |u| ≤ 1) {s : ℝ}
    (h : |fit d s| < 1) :
    |(s - response d u) / size d| ≤ |fit d s - u| := by
  have he := (response_abs hd hu (fit_mem d s)).2
  rw [response_of_interior h] at he
  rw [abs_div, abs_of_pos (size_pos d), div_le_iff₀' (size_pos d)]
  exact he

variable {I : ℕ → Type*} [∀ n, Fintype (I n)]
  {D : ∀ n, I n → ℝ} (V : ∀ n, I n → ℝ)

theorem rate_tendsto_iff (D : ∀ n, I n → ℝ) (u : ℝ) :
    Tendsto (fun n => rate (D n) (V n) u) atTop (𝓝 0) ↔
    Tendsto (fun n => fit (D n) (drift (V n) (D n))) atTop (𝓝 u) ∧
    Tendsto (fun n => precision (D n) (drift (V n) (D n))) atTop atTop := by
  let s n := drift (V n) (D n)
  rw [tendsto_iff_dist_tendsto_zero (a := u)]
  simp only [Real.dist_eq]
  constructor
  · intro h
    have he : Tendsto (fun n => scale (D n) (s n) u) atTop (𝓝 0) := by
      simpa only [rate, Real.sqrt_sq (scale_pos _ _ _).le, Real.sqrt_zero] using h.sqrt
    have hw : Tendsto (fun n => width (D n) (s n)) atTop (𝓝 0) :=
      tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
        (fun n => (width_pos _ _).le) (fun n => width_le_scale _ _ _)
    have ht := tendsto_inv_nhdsGT_zero.comp
      (tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ hw
        (Eventually.of_forall fun n => width_pos _ _))
    exact ⟨tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => abs_nonneg _) (fun _ => distance_le_scale _ _ _),
      by simpa only [Function.comp_def, width, inv_inv] using ht⟩
  · rintro ⟨hf, hp⟩
    simpa only [Pi.inv_def, rate, scale, width, zero_add, zero_pow (by decide : 2 ≠ 0)] using
      (hf.add hp.inv_tendsto_atTop).pow 2

theorem precision_tendsto (h : Tendsto (fun n => strength (D n)) atTop atTop) :
    Tendsto (fun n => precision (D n) (drift (V n) (D n))) atTop atTop :=
  tendsto_atTop_mono (fun _ => root_le _ _)
    (Real.tendsto_sqrt_atTop.comp (tendsto_atTop_add_const_left _ 1 h))

theorem information_of_interior (hu : |u| < 1)
    (h : Tendsto (fun n => rate (D n) (V n) u) atTop (𝓝 0)) :
    Tendsto (fun n => strength (D n)) atTop atTop := by
  obtain ⟨hf, hp⟩ := (rate_tendsto_iff V D u).mp h
  have ht := (tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp hp
  refine (tendsto_atTop_add_const_left _ (-1) ht).congr' ?_
  filter_upwards [hf.abs.eventually (gt_mem_nhds hu)] with n hn
  rw [Function.comp_apply, precision, excess_of_interior hn, add_zero,
    Real.sq_sqrt (size_pos _).le, size]
  ring

theorem scoreBias_eq (d v : ι → ℝ) (u : ℝ) :
    scoreBias d v u = (drift v d - response d u) / size d + u / size d := by
  unfold scoreBias response
  ring

theorem center_tendsto (hd : ∀ n i, |D n i| ≤ 1) (hu : |u| ≤ 1)
    (hB : Tendsto (fun n => strength (D n)) atTop atTop)
    (hs : Tendsto (fun n => scoreBias (D n) (V n) u) atTop (𝓝 0)) :
    Tendsto (fun n => fit (D n) (drift (V n) (D n))) atTop (𝓝 u) := by
  have hl : Tendsto (fun n => u / size (D n)) atTop (𝓝 0) := by
    simpa only [div_eq_mul_inv, mul_zero, Pi.inv_def, size] using
      (tendsto_atTop_add_const_left _ 1 hB).inv_tendsto_atTop.const_mul u
  have he := (hs.sub hl).abs.div_const (2 * curvature)
  simp only [scoreBias_eq, add_sub_cancel_right, sub_zero, abs_zero, zero_div] at he
  rw [tendsto_iff_dist_tendsto_zero]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
    (fun _ => dist_nonneg) (fun n => by rw [Real.dist_eq]; exact distance_bound (hd n) hu _)

theorem rate_interior_iff (hd : ∀ n i, |D n i| ≤ 1) (hu : |u| < 1) :
    Tendsto (fun n => rate (D n) (V n) u) atTop (𝓝 0) ↔
    Tendsto (fun n => strength (D n)) atTop atTop ∧
    Tendsto (fun n => scoreBias (D n) (V n) u) atTop (𝓝 0) := by
  constructor
  · intro h
    have hB := information_of_interior V hu h
    have hf := ((rate_tendsto_iff V D u).mp h).1
    have hl : Tendsto (fun n => u / size (D n)) atTop (𝓝 0) := by
      simpa only [div_eq_mul_inv, mul_zero, Pi.inv_def, size] using
        (tendsto_atTop_add_const_left _ 1 hB).inv_tendsto_atTop.const_mul u
    have he : Tendsto (fun n => (drift (V n) (D n) - response (D n) u) / size (D n))
        atTop (𝓝 0) := by
      rw [tendsto_zero_iff_abs_tendsto_zero]
      have ht := tendsto_iff_dist_tendsto_zero.mp hf
      simp only [Real.dist_eq] at ht
      refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
        (Eventually.of_forall fun _ => abs_nonneg _) ?_
      filter_upwards [hf.abs.eventually (gt_mem_nhds hu)] with n hn
      exact response_bound (hd n) hu.le hn
    refine ⟨hB, ?_⟩
    simp_rw [scoreBias_eq]
    simpa using he.add hl
  · rintro ⟨hB, hs⟩
    exact (rate_tendsto_iff V D u).mpr
      ⟨center_tendsto V hd hu.le hB hs, precision_tendsto V hB⟩

variable [∀ n, DecidableEq (I n)]

theorem mean_consistent_iff (hd : ∀ n i, |D n i| ≤ 1) (hu : |u| < 1) :
    Tendsto (fun n => meanLoss (D n) (V n) u) atTop (𝓝 0) ↔
    Tendsto (fun n => strength (D n)) atTop atTop ∧
    Tendsto (fun n => scoreBias (D n) (V n) u) atTop (𝓝 0) :=
  (mean_order V (fun _ => u) hd).tendsto_zero_iff.trans (rate_interior_iff V hd hu)

theorem consistent_iff {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {X : ∀ n, Ω → I n → Bool}
    (hd : ∀ n i, |D n i| ≤ 1)
    (h : ∀ n, MeasurePreserving (X n) P (law (V n)).toPMF.toMeasure) (hu : |u| < 1) :
    TendstoInMeasure P (fun n ω => loss (D n) (X n ω) u) atTop (fun _ => 0) ↔
    Tendsto (fun n => strength (D n)) atTop atTop ∧
    Tendsto (fun n => scoreBias (D n) (V n) u) atTop (𝓝 0) :=
  (mean_iff_probability V (fun _ => u) hd h).symm.trans (mean_consistent_iff V hd hu)

end Rati.SLT.DiscountProbe.Calibration
