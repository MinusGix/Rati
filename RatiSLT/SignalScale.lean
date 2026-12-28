/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdjustedOdds
import RatiSLT.SignalComparison

/-! # The signal multiplier at the direct cutoff -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom

def cutoffWidth (D : Design) (V : ℕ → ℝ) (n : ℕ) :=
  rewardRadius (atomPrecision D V n)

def signalScale (D : Design) (V S : ℕ → ℝ) (n : ℕ) :=
  signalBoost (cutoffWidth D V n) (S n)

def latentCoefficient (D : Design) (V S : ℕ → ℝ) (n : ℕ) :=
  S n / signalScale D V S n

theorem cutoffWidth_zero (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) : Tendsto (cutoffWidth D V) atTop (𝓝 0) := by
  have hh := ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop (h.window ht).narrows).sqrt
  rw [Real.sqrt_zero] at hh
  exact hh

theorem cutoff_log (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) :
    Tendsto (fun n => -Real.log (cutoffWidth D V n)) atTop atTop := by
  have hl := Real.tendsto_log_atTop.comp (h.window ht).narrows
  have hh := (tendsto_atTop_add_const_right _ (-Real.log 2) hl).atTop_div_const zero_lt_two
  refine hh.congr' ?_
  filter_upwards [(h.window ht).basic] with n hn
  have hj := zero_lt_one.trans hn.2.1
  simp only [Function.comp_apply, cutoffWidth, rewardRadius, Real.log_sqrt
    (show 0 ≤ 2 / atomPrecision D V n by positivity), Real.log_div two_ne_zero hj.ne']
  ring

theorem cutoff_valid (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    ∀ᶠ n in atTop, cutoffWidth D V n ∈ Ioc (0 : ℝ) 1 ∧
      1 + S n ≤ signalScale D V S n ∧ 0 < signalScale D V S n := by
  filter_upwards [(cutoff_log ht h).eventually (eventually_ge_atTop 1), hs,
    (cutoffWidth_zero ht h).eventually (gt_mem_nhds zero_lt_one), (h.window ht).basic]
    with n hl hs' hh hn
  have hj := zero_lt_one.trans hn.2.1
  have hu : 1 + S n ≤ signalScale D V S n := add_le_add le_rfl (le_mul_of_one_le_right hs' hl)
  exact ⟨⟨by unfold cutoffWidth rewardRadius; positivity, hh.le⟩, hu,
    (add_pos_of_pos_of_nonneg zero_lt_one hs').trans_le hu⟩

theorem coefficient_zero (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) :
    Tendsto (latentCoefficient D V S) atTop (𝓝 0) := by
  have hl := cutoff_log ht h
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    ((tendsto_const_nhds (x := (1 : ℝ))).div_atTop hl) ?_ ?_
  · filter_upwards [cutoff_valid ht h hs, hs] with n hn hi
    exact div_nonneg hi hn.2.2.le
  filter_upwards [cutoff_valid ht h hs, hl.eventually (eventually_gt_atTop 0)] with n hn hi
  rw [latentCoefficient, div_le_div_iff₀ hn.2.2 hi, one_mul]
  exact le_add_of_nonneg_left zero_le_one

theorem next_moment_scale {n : ℕ} (hj : 0 < atomPrecision D V n) (hp : 0 ≤ p) :
    ((cutoffWidth D V n ^ 2)⁻¹ / 2) * directEstimate D V (p + 2) n /
      directEstimate D V p n = (p + 1) / (2 * (p + 3)) := by
  have hw : 0 < rewardRadius (atomPrecision D V n) := by unfold rewardRadius; positivity
  rw [directEstimate, directEstimate, cutoffWidth, momentScale_eq hj, momentScale_eq hj,
    Real.rpow_add hw, Real.rpow_two, show p + 2 + 1 = p + 3 by ring]
  field_simp

theorem short_scale {n : ℕ} (hj : 0 < atomPrecision D V n) (hp : 0 ≤ p) :
    cutoffWidth D V n ^ p * cutoffWidth D V n / directEstimate D V p n = p + 1 := by
  have hw : 0 < rewardRadius (atomPrecision D V n) := by unfold rewardRadius; positivity
  rw [directEstimate, cutoffWidth, momentScale_eq hj]
  field_simp

theorem signal_budget (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 ≤ p) :
    ∀ᶠ n in atTop, V n * (1 + S n * allowance (time (D n))) / signalScale D V S n ≤
      directEstimate D V p n * (Real.exp (middleLimit D V n) / time (D n)) := by
  have hw := h.window ht
  have ht' := time_top (n := id) ht
  filter_upwards [hw.basic, hw.clock, hs, ht'.eventually (eventually_ge_atTop (p + 1)),
    (allowance_zero.comp ht').eventually (gt_mem_nhds zero_lt_one),
    (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1),
    hw.middle_large (p + 5), cutoff_valid ht h hs] with n hn hc hs' hp' ha hb hm hv
  let t := time (D n)
  have hj := zero_lt_one.trans hn.2.1
  have ht₀ : 0 < t := time_pos (D n)
  have ht₁ : 1 ≤ t := hn.2.2.1.le
  change p + 1 ≤ t at hp'
  have h₁ : atomPrecision D V n ≤ t := (le_mul_of_one_le_right hj.le hb).trans_eq hc.symm
  have h₂ : allowance t ≤ t := by
    have hh : (1 + 2 * allowance t) / t < 1 := ha
    linarith only [(div_lt_one ht₀).mp hh, ht₀]
  have h₃ : (1 + S n * allowance t) / signalScale D V S n ≤ t := by
    rw [div_le_iff₀ hv.2.2]
    refine (add_le_add ht₁ (mul_le_mul_of_nonneg_left h₂ hs')).trans ?_
    rw [mul_comm (S n), ← mul_one_add]
    exact mul_le_mul_of_nonneg_left hv.2.1 ht₀.le
  have h₄ : 1 ≤ directEstimate D V p n * t ^ (p + 3) := by
    refine (momentScale_bound hj h₁ hp).trans (mul_le_mul_of_nonneg_left ?_
      (momentScale_pos hj hp).le)
    refine (mul_le_mul_of_nonneg_right hp' (by positivity)).trans ?_
    rw [mul_comm, ← Real.rpow_add_one ht₀.ne']
    exact Real.rpow_le_rpow_of_exponent_le ht₁ (by linarith only [hp])
  have hv' : V n ≤ atomSize D V n :=
    le_mul_of_one_le_left hn.2.2.2.le (Real.one_le_sqrt.mpr ht₁)
  rw [mul_div_assoc]
  refine ((mul_le_mul_of_nonneg_left h₃ hn.2.2.2.le).trans
    (mul_le_mul_of_nonneg_right hv' ht₀.le)).trans ?_
  have hu := zero_lt_one.trans hn.1
  refine (le_mul_of_one_le_left (mul_nonneg hu.le ht₀.le) h₄).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((le_div_iff₀ ht₀).mpr ?_) (momentScale_pos hj hp).le
  refine le_trans (le_of_eq ?_) hm
  change t ^ (p + 3) * (atomSize D V n * t) * t = atomSize D V n * t ^ (p + 5)
  rw [show p + 5 = p + 3 + 2 by ring, Real.rpow_add ht₀ (p + 3) 2, Real.rpow_two]
  ring

end Rati.SLT.DiscountProbe.Local
