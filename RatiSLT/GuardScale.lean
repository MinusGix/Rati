/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.GuardedCut

/-! # A lower bound for the mixed rule at large latent odds

The adjusted log size can grow arbitrarily slowly. The smoothing
probability, the change of score unit and the gain scale each cost
at most a logarithmic factor.
-/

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
variable {b k : ℝ} {U : ℕ → Ω → ℝ}
variable {n : ℕ}

theorem width_log_le (hn : 1 ≤ Real.log (atomSize D V n)) :
    -Real.log (cutoffWidth D V n) ≤ Real.log (time (D n)) := by
  have ht : 1 ≤ time (D n) := by
    unfold time
    linarith only [strength_nonneg (D n)]
  have hl := zero_lt_one.trans_le hn
  have hh := time_pos (D n)
  have hj : 0 < atomPrecision D V n := div_pos hh hl
  rw [cutoffWidth, rewardRadius, Real.log_sqrt (by positivity),
    Real.log_div two_ne_zero hj.ne', atomPrecision, Real.log_div hh.ne' hl.ne']
  linarith only [Real.log_nonneg ht, Real.log_nonneg hn,
    Real.log_nonneg (show (1 : ℝ) ≤ 2 by norm_num)]

theorem contrast_large {w ρ L : ℝ} (hw : w ∈ Ioc (0 : ℝ) 1) (hp : 0 < p)
    (ha : criticalOdds w p ≤ 1) (hρ : 1 / L ≤ ρ) (hl : 1 ≤ L) (hu : -Real.log w ≤ L) :
    1 / (4 * L) ≤ contrastScale w ρ p := by
  have ha' := criticalOdds_pos hw.1 hp
  have hL := zero_lt_one.trans_le hl
  have hr := (one_div_pos.mpr hL).trans_le hρ
  have hb : 0 < signalBoost w ρ := by
    have hh := neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2)
    unfold signalBoost
    positivity
  have h₁ : criticalOdds w p * ρ ≤ criticalOdds w p + ρ ^ 2 := by
    linarith only [sq_nonneg (criticalOdds w p - ρ), mul_le_of_le_one_right ha'.le ha,
      ha', sq_nonneg ρ]
  have h₂ : signalBoost w ρ ≤ 2 * (ρ * L) := by
    unfold signalBoost
    linarith only [(div_le_iff₀ hL).mp hρ, mul_le_mul_of_nonneg_left hu hr.le]
  rw [contrastScale, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  refine (mul_le_mul_of_nonneg_left h₂ (add_nonneg ha'.le hr.le)).trans ?_
  linarith only [mul_le_mul_of_nonneg_right h₁ hL.le, mul_nonneg ha'.le hL.le]

theorem guard_factor {a s q L c g v : ℝ} (hc : 0 < c) (hl : 1 ≤ L)
    (ha : a = 1 / L) (hq : 1 / L ≤ q) (hs : 1 / (4 * L) ≤ s)
    (hv : c * q * s ≤ v) (hg : a * v ≤ g) :
    c / 4 ≤ L ^ 3 * g := by
  have hp := zero_lt_one.trans_le hl
  have h₁ := mul_le_mul (mul_le_mul_of_nonneg_left hq hc.le) hs
    (by positivity) (mul_nonneg hc.le ((by positivity : 0 < 1 / L).le.trans hq))
  rw [ha] at hg
  refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_left (h₁.trans hv) (by positivity : 0 ≤ 1 / L)).trans hg)
    (by positivity : 0 ≤ L ^ 3))
  field_simp

variable (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D (adjustedAtom D R S)) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
include hx hd ht h hs

theorem guard_large (hp : 0 < p)
    {K : ℝ} (hK : 0 < K)
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n))) :
    ∃ c > 0, ∀ᶠ n in atTop, 1 / Real.log (time (D n)) ≤ S n →
      c ≤ Real.log (time (D n)) ^ 3 * decisionGap P D Y R S p n (guardedCut D Y R p n) := by
  obtain ⟨c, hc, hh⟩ := soft_margin hx hd ht h hs hp
  have ht' : Tendsto (fun n => Real.log (time (D n))) atTop atTop :=
    Real.tendsto_log_atTop.comp (time_top (n := id) ht)
  have hv := Real.tendsto_log_atTop.comp h.grows
  refine ⟨c / K / 4, by positivity, ?_⟩
  filter_upwards [hh, hu, ht'.eventually (eventually_ge_atTop 1),
    h.grows.eventually (eventually_gt_atTop 1), hv.eventually (eventually_ge_atTop 1),
    (criticalOdds_zero ht h hp).eventually (ge_mem_nhds zero_lt_one),
    original_pos h hs, cutoff_valid ht h hs] with n hg hb ht₀ hn hl ha hr hw hi
  have hi' := (one_div_pos.mpr (zero_lt_one.trans_le ht₀)).le.trans hi
  have ht₁ := hn.trans_le (adjusted_size hi' hn)
  have hq : 1 / Real.log (time (D n)) ≤ K * scoreFraction D R S n := by
    have h₁ := div_le_div₀ (Real.log_pos hn).le hl (Real.log_pos ht₁) hb
    rw [mul_comm K, ← div_div] at h₁
    exact (div_le_iff₀ hK).mp h₁ |>.trans_eq (mul_comm _ K)
  have hg' : c / K * (K * scoreFraction D R S n) * gainScale D R S p n ≤
      decisionGap P D Y R S p n (softCut (scorePosition D Y (atomSize D R) n)) := by
    rw [← mul_assoc, div_mul_cancel₀ _ hK.ne']
    exact hg
  exact guard_factor (div_pos hc hK) ht₀ (guardRate_eq ht₀) hq
    (contrast_large hw.1 hp ha hi ht₀ (width_log_le hl)) hg'
    (guardedCut_bounds (hx n) hr.le ht₁ hi' hp).2

theorem guard_escape (hp : 0 < p)
    {K : ℝ} (hK : 0 < K)
    (hu : ∀ᶠ n in atTop, Real.log (atomSize D R n) ≤ K * Real.log (time (D n)))
    (he : Tendsto (fun n => Real.log (time (D n)) ^ 3 * priceUnit D R p n) atTop (𝓝 0))
    (hv : DominantAtom D R) (C : ℝ) :
    ∀ᶠ n in atTop, 1 / Real.log (time (D n)) ≤ S n →
      C < decisionGap P D Y R S p n (guardedCut D Y R p n) / priceUnit D R p n := by
  obtain ⟨c, hc, hh⟩ := guard_large hx hd ht h hs hp hK hu
  have hl := he.const_mul C
  rw [mul_zero] at hl
  filter_upwards [hh, hl.eventually (gt_mem_nhds hc), priceUnit_pos ht hv hp,
    (time_top (n := id) ht).eventually (eventually_gt_atTop 1)] with n hi hn hp' ht' hs'
  rw [lt_div_iff₀ hp', ← mul_lt_mul_iff_right₀ (pow_pos (Real.log_pos ht') 3), mul_left_comm]
  exact hn.trans_le (hi hs')

end Rati.SLT.DiscountProbe.Local
