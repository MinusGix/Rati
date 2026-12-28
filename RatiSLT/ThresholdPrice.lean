/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ThresholdWindow

/-! # A least favorable sequence for any localizing reference

The latent weight at the saddle price preserves the log size even
when the reference grows faster than any power of time. Compare
log time to the log size plus the log of the inverse width.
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
variable {K : ℝ} {A : ℕ → ℝ}

def saddleOdds (D : Design) (R : ℕ → ℝ) (p : ℝ) (n : ℕ) :=
  leastPrice p * priceUnit D R p n

theorem allowance_bound (hn : 1 ≤ Real.log (atomSize D R n))
    (hw : cutoffWidth D R n ∈ Ioc (0 : ℝ) 1) :
    allowance (time (D n)) / Real.log (atomSize D R n) ≤
      1 + Real.exp (1 / 2) + -Real.log (cutoffWidth D R n) := by
  have hl := zero_lt_one.trans_le hn
  have ht := time_pos (D n)
  have hj : 0 < atomPrecision D R n := div_pos ht hl
  have hh := le_mul_of_one_le_right
    (add_nonneg (Real.exp_pos (1 / 2)).le (neg_nonneg.mpr (Real.log_nonpos hw.1.le hw.2))) hn
  rw [div_le_iff₀ hl, add_assoc, add_mul, one_mul]
  refine le_trans ?_ (add_le_add le_rfl hh)
  rw [cutoffWidth, rewardRadius, Real.log_sqrt (by positivity),
    Real.log_div two_ne_zero hj.ne', atomPrecision, Real.log_div ht.ne' hl.ne', allowance]
  have hb := Real.log_le_sub_one_of_pos (mul_pos zero_lt_two hl)
  rw [Real.log_mul two_ne_zero hl.ne'] at hb
  linarith only [hb]

theorem price_adjustment (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 < p) :
    Tendsto (fun n => priceUnit D R p n *
      (allowance (time (D n)) / Real.log (atomSize D R n))) atTop (𝓝 0) := by
  have hs : ∀ᶠ _ : ℕ in atTop, (0 : ℝ) ≤ 1 := Eventually.of_forall fun _ => zero_le_one
  have hh := ((rootOdds_zero ht h hp).mul_const (1 + Real.exp (1 / 2))).add
    (rootOdds_log_zero ht h hs hp)
  rw [zero_mul, zero_add] at hh
  have hg := (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_ge_atTop 1)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [priceUnit_pos ht h hp, hg] with n hn hi
    exact mul_nonneg hn.le (div_nonneg (allowance_pos _).le (zero_le_one.trans hi))
  filter_upwards [priceUnit_pos ht h hp, hg, cutoff_valid ht h hs] with n hn hi hw
  rw [← mul_add]
  exact mul_le_mul_of_nonneg_left (allowance_bound hi hw.1) hn.le

theorem same_scale_of_price (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 < p) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hk : Tendsto (fun n => S n / priceUnit D R p n) atTop (𝓝 k)) :
    DominantAtom D (adjustedAtom D R S) ∧
    Tendsto (fun n => Real.log (atomSize D (adjustedAtom D R S) n) /
      Real.log (atomSize D R n)) atTop (𝓝 1) := by
  have hh := hk.mul (price_adjustment ht h hp)
  rw [mul_zero] at hh
  apply h.adjusted hs
  have hg := (Real.tendsto_log_atTop.comp h.grows).eventually (eventually_gt_atTop 0)
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hh ?_ ?_
  · filter_upwards [hs, hg] with n hi hn
    exact div_nonneg (Real.log_nonneg (le_add_of_nonneg_right
      (mul_nonneg hi (allowance_pos _).le))) hn.le
  filter_upwards [hs, hg, priceUnit_pos ht h hp] with n hi hn hu
  rw [← mul_assoc, div_mul_cancel₀ _ hu.ne', ← mul_div_assoc]
  refine div_le_div_of_nonneg_right ?_ hn.le
  simpa only [adjustment, add_sub_cancel_left] using
    Real.log_le_sub_one_of_pos (adjustment_pos hi D)

theorem saddleOdds_valid (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D R) (hp : 0 < p) :
    (∀ᶠ n in atTop, 0 ≤ saddleOdds D R p n) ∧
    Tendsto (fun n => saddleOdds D R p n / priceUnit D R p n) atTop (𝓝 (leastPrice p)) := by
  have hh := priceUnit_pos ht h hp
  exact ⟨hh.mono fun _ hi => (mul_pos (leastPrice_pos hp) hi).le,
    tendsto_const_nhds.congr' (hh.mono fun _ hi => (mul_div_cancel_right₀ _ hi.ne').symm)⟩

end Rati.SLT.DiscountProbe.Local
