/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.AdjustedWindow
import RatiSLT.MovingScore

/-! # Bounds on the effective null weight from the observed score -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory

/-- Use a data-independent upper bound on the latent evidence ratio. -/
def adjustedAtom (D : Design) (R S : ℕ → ℝ) (n : ℕ) :=
  R n / (1 + S n * allowance (time (D n)))

theorem allowance_pos {ι : Type*} [Fintype ι] (d : ι → ℝ) : 0 < allowance (time d) :=
  add_pos_of_nonneg_of_pos (div_nonneg (Real.log_nonneg (by
    have := strength_nonneg d
    unfold time
    linarith)) zero_le_two) (Real.exp_pos _)

theorem adjusted_eq {n : ℕ} (hs : 0 ≤ S n) (R : ℕ → ℝ) (D : Design) :
    adjustedAtom D R S n * (1 + S n * allowance (time (D n))) = R n :=
  div_mul_cancel₀ _ (one_pos.trans_le
    (le_add_of_nonneg_right (mul_nonneg hs (allowance_pos _).le))).ne'

private theorem allowance_bound {j b : ℝ} (hb : 16 ≤ b) (hj : 16 ≤ Real.log j)
    (hj' : 0 < j) (he : Real.exp (1 / 2) ≤ b) :
    allowance (j * (j * b)) ≤ b * ((Real.log j - 6) / 2) := by
  have hb' : 0 < b := by linarith only [hb]
  rw [allowance, Real.log_mul hj'.ne' (by positivity), Real.log_mul hj'.ne' hb'.ne']
  nlinarith only [he, hb, hj, Real.log_le_self hb'.le]

theorem factor_on_middle {ι : Type*} [Fintype ι] {d : ι → ℝ} (hd : ∀ i, |d i| ≤ 1)
    {j b : ℝ} (hj : 1 ≤ j) (hb : 16 ≤ b) (hl : 16 ≤ Real.log j) (he : Real.exp (1 / 2) ≤ b)
    (ht : time d = j * (j * b)) (hg : riskGap j (j * b) ≤ 1)
    (a : ι → Bool) (ha : tilt d a ^ 2 / 4 ≤ j * b) :
    allowance (time d) ≤ b * factor (likelihood d a) := by
  have hp := zero_lt_one.trans_le hj
  have hq : 1 ≤ b := by linarith only [hb]
  have hm := one_le_mul_of_one_le_of_one_le hj hq
  have hs : tilt d a ^ 2 / (2 * (j * b)) ≤ 2 :=
    (div_le_iff₀ (by have := zero_lt_one.trans_le hm; positivity)).mpr (by linarith only [ha])
  have hc := (abs_le.mp (scaled_cost_score hd hp hm ht hs)).2
  have hf := factor_lower (continuous_likelihood d a) (likelihood_pos d a) hj
  rw [ht]
  refine (allowance_bound hb hl hp he).trans (mul_le_mul_of_nonneg_left ?_ (by linarith))
  linarith only [hc, hs, hg, hf]

def middleLimit (D : Design) (V : ℕ → ℝ) (n : ℕ) :=
  √(atomPrecision D V n) * Real.log (atomSize D V n)

theorem middle_factor (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) :
    ∀ᶠ n in atTop, ∀ a : Fin n → Bool, tilt (D n) a ^ 2 / 4 ≤ middleLimit D V n →
      allowance (time (D n)) ≤ Real.log (atomSize D V n) * factor (likelihood (D n) a) := by
  have hw := h.window ht
  have hb := Real.tendsto_log_atTop.comp hw.grows
  have hj := Real.tendsto_sqrt_atTop.comp hw.narrows
  have hv := (tendsto_const_nhds (x := (1 : ℝ))).div_atTop
    (hw.middle_top.const_mul_atTop zero_lt_two)
  have hr := (tendsto_const_nhds (x := 25 * errorCoeff)).div_atTop
    (hj.const_mul_atTop zero_lt_two)
  have hg := hv.add hr
  rw [add_zero] at hg
  filter_upwards [hj.eventually (eventually_ge_atTop 1), hb.eventually (eventually_ge_atTop 16),
    (Real.tendsto_log_atTop.comp hj).eventually (eventually_ge_atTop 16),
    hb.eventually (eventually_ge_atTop (Real.exp (1 / 2))), hw.middle,
    hg.eventually (gt_mem_nhds zero_lt_one)] with n hj' hb' hl he hh hq
  exact factor_on_middle (hd n) hj' hb' hl he hh hq.le

theorem relaxed_bound {n : ℕ} (hv : 0 ≤ V n) (hs : 0 ≤ S n)
    (hb : 1 ≤ Real.log (atomSize D V n)) {k : ℝ}
    (hk : allowance (time (D n)) ≤ Real.log (atomSize D V n) * k) :
    V n * (1 + S n * allowance (time (D n))) ≤ relaxedOdds D V n * (1 + S n * k) := by
  rw [relaxedOdds, mul_assoc, mul_add (Real.log _), mul_one, mul_left_comm (Real.log _)]
  exact mul_le_mul_of_nonneg_left (add_le_add hb (mul_le_mul_of_nonneg_left hk hs)) hv

end Rati.SLT.DiscountProbe.Local
