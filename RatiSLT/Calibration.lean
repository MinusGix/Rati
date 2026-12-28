/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProjectionTails
import RatiSLT.ProbeCalculus

/-!
# Fitting a possibly miscalibrated discount schedule

The learner expects action log odds 2 dᵢ x for an unknown x in [-1,1].
The actual log odds can be arbitrary. The only statistic the learner
uses is the projection of the signs onto d. A unit quadratic penalty
makes its inverse response unique even for an uninformative design.
This penalty is only used to locate the posterior, leaving the prior
and actual likelihood unchanged.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Calibration

open Rati.Learning BinaryRegression Set

variable {ι : Type*} [Fintype ι] (d : ι → ℝ)

/-- Regularized information in the learner's experiment. -/
def size := 1 + strength d

/-- The derivative of the regularized log partition function. -/
def response (u : ℝ) := u + drift (fun i => d i * u) d

theorem size_ge : 1 ≤ size d := le_add_of_nonneg_right (strength_nonneg _)

theorem size_pos : 0 < size d := zero_lt_one.trans_le (size_ge _)

theorem score_eq (u : ℝ) (a : ι → Bool) :
    score d u a = projection 0 d a - response d u + u := by
  rw [projection_shift (fun i => d i * u), response]
  change score d u a = score d u a + _ - _ + _
  ring

theorem continuous_response : Continuous (response d) := by
  have ht : Continuous Real.tanh := continuous_iff_continuousAt.mpr fun x =>
    (deriv_tanh x).continuousAt
  unfold response drift
  fun_prop

theorem response_zero : response d 0 = 0 := by simp [response, drift]

theorem response_neg (u : ℝ) : response d (-u) = -response d u := by
  simp [response, drift, Finset.sum_neg_distrib, Real.tanh_neg, add_comm]

theorem response_difference (x y : ℝ) :
    (response d y - response d x) * (y - x) =
    (y - x) ^ 2 + divergence d x y + divergence d y x := by
  have h := score_difference d (fun _ => false) x y
  rw [score_eq, score_eq] at h
  linarith only [h]

theorem response_strictMono : StrictMono (response d) := by
  have hn x y : 0 ≤ divergence d x y := Finset.sum_nonneg fun _ _ =>
    klDiv_nonneg fun _ _ => (choice_pos _ _).ne'
  intro x y h
  have hp := sub_pos.mpr h
  have hi : 0 < (response d y - response d x) * (y - x) := by
    rw [response_difference]
    exact add_pos_of_pos_of_nonneg (add_pos_of_pos_of_nonneg (by positivity) (hn x y)) (hn y x)
  exact sub_pos.mp (pos_of_mul_pos_left hi hp.le)

theorem response_pos : 0 < response d 1 :=
  (response_zero d).symm.trans_lt (response_strictMono d zero_lt_one)

variable {d} {x y : ℝ}

theorem response_slope (hd : ∀ i, |d i| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) (h : x ≤ y) :
    2 * curvature * size d * (y - x) ≤ response d y - response d x ∧
    response d y - response d x ≤ size d * (y - x) := by
  rcases h.eq_or_lt with rfl | h
  · simp
  obtain ⟨hl, hu⟩ := divergence_bounds hd hx hy
  obtain ⟨hl', hu'⟩ := divergence_bounds hd hy hx
  rw [sub_sq_comm] at hl' hu'
  have he := mul_le_mul_of_nonneg_right curvature_le_half (sq_nonneg (y - x))
  unfold size
  constructor <;> apply (mul_le_mul_iff_left₀ (sub_pos.mpr h)).mp <;>
    rw [response_difference] <;> linarith only [hl, hl', hu, hu', he]

theorem response_abs (hd : ∀ i, |d i| ≤ 1) (hx : |x| ≤ 1) (hy : |y| ≤ 1) :
    2 * curvature * size d * |y - x| ≤ |response d y - response d x| ∧
    |response d y - response d x| ≤ size d * |y - x| := by
  rcases le_total x y with h | h
  · rw [abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr ((response_strictMono d).monotone h))]
    exact response_slope hd hx hy h
  · rw [abs_sub_comm, abs_sub_comm (response d y), abs_of_nonneg (sub_nonneg.mpr h),
      abs_of_nonneg (sub_nonneg.mpr ((response_strictMono d).monotone h))]
    exact response_slope hd hy hx h

variable (d)

/-- Clip the signed statistic to the range of the regularized response. -/
def clipped (s : ℝ) := max (-(response d 1)) (min (response d 1) s)

theorem clipped_mem (s : ℝ) : clipped d s ∈ Icc (response d (-1)) (response d 1) := by
  rw [response_neg]
  exact ⟨le_max_left _ _, max_le (by linarith only [response_pos d]) (min_le_left _ _)⟩

private theorem exists_fit (s : ℝ) :
    ∃ w ∈ Icc (-1 : ℝ) 1, response d w = clipped d s :=
  intermediate_value_Icc (by norm_num : (-1 : ℝ) ≤ 1)
    (continuous_response d).continuousOn (clipped_mem d s)

/-- The center corresponding to a realized or expected statistic. -/
def fit (s : ℝ) := (exists_fit d s).choose

theorem fit_mem (s : ℝ) : |fit d s| ≤ 1 := abs_le.mpr (exists_fit d s).choose_spec.1

theorem response_fit (s : ℝ) : response d (fit d s) = clipped d s :=
  (exists_fit d s).choose_spec.2

theorem clipped_low {s : ℝ} (h : s ≤ -response d 1) : clipped d s = -response d 1 :=
  max_eq_left ((min_le_right _ _).trans h)

theorem clipped_high {s : ℝ} (h : response d 1 ≤ s) : clipped d s = response d 1 := by
  rw [clipped, min_eq_left h, max_eq_right (by linarith only [response_pos d])]

theorem clipped_middle {s : ℝ} (h : |s| ≤ response d 1) : clipped d s = s := by
  rw [clipped, min_eq_right (abs_le.mp h).2, max_eq_right (abs_le.mp h).1]

theorem clipped_response {u : ℝ} (hu : |u| ≤ 1) : clipped d (response d u) = response d u := by
  apply clipped_middle
  have h := (response_strictMono d).monotone
  obtain ⟨hl, hh⟩ := abs_le.mp hu
  exact abs_le.mpr ⟨(response_neg d 1).symm.trans_le (h hl), h hh⟩

theorem fit_low {s : ℝ} (h : s ≤ -response d 1) : fit d s = -1 := by
  apply (response_strictMono d).injective
  rw [response_fit, clipped_low d h, response_neg]

theorem fit_high {s : ℝ} (h : response d 1 ≤ s) : fit d s = 1 := by
  apply (response_strictMono d).injective
  rw [response_fit, clipped_high d h]

theorem fit_response {u : ℝ} (hu : |u| ≤ 1) : fit d (response d u) = u :=
  (response_strictMono d).injective ((response_fit _ _).trans (clipped_response d hu))

theorem clipped_lipschitz (s t : ℝ) :
    |clipped d s - clipped d t| ≤ |s - t| := by
  have h := abs_max_sub_max_le_max (-response d 1) (min (response d 1) s)
    (-response d 1) (min (response d 1) t)
  refine h.trans (max_le ?_ ((abs_min_sub_min_le_max _ _ _ _).trans (max_le ?_ le_rfl))) <;>
    simp

/-- Excess beyond the attainable range. This controls posterior width
even when the learner's assumed information is bounded. -/
def excess (s : ℝ) := max (|s| - response d 1) 0

theorem excess_nonneg (s : ℝ) : 0 ≤ excess d s := le_max_right _ _

theorem excess_lipschitz (s t : ℝ) :
    |excess d s - excess d t| ≤ |s - t| := by
  refine (abs_max_sub_max_le_abs _ _ _).trans ?_
  rw [sub_sub_sub_cancel_right]
  exact abs_abs_sub_abs_le_abs_sub _ _

theorem excess_eq (s : ℝ) : excess d s = |s - clipped d s| := by
  rcases le_total s (-response d 1) with h | h
  · rw [clipped_low d h, abs_of_nonpos (sub_nonpos.mpr h), excess,
      abs_of_nonpos (by linarith only [h, response_pos d] : s ≤ 0),
      max_eq_left (by linarith only [h])]
    ring
  rcases le_total (response d 1) s with h' | h'
  · rw [clipped_high d h', abs_of_nonneg (sub_nonneg.mpr h'), excess,
      abs_of_pos ((response_pos d).trans_le h'), max_eq_left (sub_nonneg.mpr h')]
  · have hx := abs_le.mpr ⟨h, h'⟩
    rw [clipped_middle d hx, sub_self, abs_zero, excess, max_eq_right (sub_nonpos.mpr hx)]

theorem excess_product (s : ℝ) {u : ℝ} (hu : |u| ≤ 1) :
    (s - clipped d s) * (u - fit d s) = -(excess d s * |u - fit d s|) := by
  rw [excess_eq]
  rcases le_total s (-response d 1) with h | h
  · rw [fit_low d h, clipped_low d h, abs_of_nonpos (sub_nonpos.mpr h),
      abs_of_nonneg (sub_nonneg.mpr (abs_le.mp hu).1)]
    ring
  rcases le_total (response d 1) s with h' | h'
  · rw [fit_high d h', clipped_high d h', abs_of_nonneg (sub_nonneg.mpr h'),
      abs_of_nonpos (sub_nonpos.mpr (abs_le.mp hu).2)]
    ring
  · rw [clipped_middle d (abs_le.mpr ⟨h, h'⟩), sub_self, abs_zero, zero_mul, zero_mul, neg_zero]

theorem excess_le_of_fit_ne {s t : ℝ} (h : fit d s ≠ fit d t) : excess d s ≤ |s - t| := by
  rw [excess_eq]
  rcases le_total s (-response d 1) with hs | hs
  · have ht : -response d 1 < t := lt_of_not_ge fun ht =>
      h ((fit_low _ hs).trans (fit_low _ ht).symm)
    rw [clipped_low d hs, abs_of_nonpos (sub_nonpos.mpr hs),
      abs_of_nonpos (sub_nonpos.mpr (hs.trans ht.le))]
    linarith
  rcases le_total (response d 1) s with hs' | hs'
  · have ht : t < response d 1 := lt_of_not_ge fun ht =>
      h ((fit_high _ hs').trans (fit_high _ ht).symm)
    rw [clipped_high d hs', abs_of_nonneg (sub_nonneg.mpr hs'),
      abs_of_nonneg (sub_nonneg.mpr (ht.le.trans hs'))]
    linarith
  · rw [clipped_middle d (abs_le.mpr ⟨hs, hs'⟩), sub_self, abs_zero]
    exact abs_nonneg _

end Rati.SLT.DiscountProbe.Calibration
