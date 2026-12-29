/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SwitchGain
import RatiSLT.LogScoreError

/-! # A deterministic constraint on the likelihood score

For one realized panel let r list the individual likelihood
ratios minus one. The log likelihood derivative at s is at
most Z − s Q / (1 + s R), where Z and Q sum r and r² and R
bounds the positive scores. This holds on the whole interval.
-/

noncomputable section
namespace Rati.SLT.Switch
open Real Set MeasureTheory Rati.Learning LawFamily Filter Asymptotics
open scoped Topology
open LikelihoodOrder

variable {I : Type*} [Fintype I] {r : I → ℝ} {s t z w J R Q F ε : ℝ}
    {A : Type*} [Fintype A] {P : unitInterval → ProbDist A ℝ} {B U : ℝ} {f : A → Bool}

def sampleScore (r : I → ℝ) := ∑ i, r i

def observedInfo (r : I → ℝ) := ∑ i, r i ^ 2

def sampleLog (r : I → ℝ) (s : ℝ) := ∑ i, log (1 + s * r i)

def sampleSlope (r : I → ℝ) (s : ℝ) := ∑ i, r i / (1 + s * r i)

theorem observedInfo_nonneg (r : I → ℝ) : 0 ≤ observedInfo r :=
  Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem cell_factor (hr : -1 < z) (hs : s ∈ Icc (0 : ℝ) 1) : 0 < 1 + s * z := by
  rcases hs.1.eq_or_lt with h|h
  · rw [← h]; norm_num
  linarith only [hs.2, mul_lt_mul_of_pos_left hr h]

theorem sampleLog_deriv (hr : ∀ i, -1 < r i) (hs : s ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (sampleLog r) (sampleSlope r s) s := by
  unfold sampleLog sampleSlope
  refine HasDerivAt.fun_sum fun i _ => ?_
  have hh : HasDerivAt (fun x => 1 + x * r i) (r i) s := by
    simpa using ((hasDerivAt_id' s).mul_const (r i)).const_add 1
  exact hh.log (cell_factor (hr i) hs).ne'

theorem sampleSlope_bound (hr : ∀ i, -1 < r i) (hR : ∀ i, r i ≤ R)
    (hs : s ∈ Icc (0 : ℝ) 1) :
    (1 + s * R) * sampleSlope r s ≤ (1 + s * R) * sampleScore r - s * observedInfo r := by
  unfold sampleSlope sampleScore observedInfo
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  rw [← mul_div_assoc, div_le_iff₀ (cell_factor (hr i) hs)]
  linarith only [mul_le_mul_of_nonneg_left (hR i) (mul_nonneg (sq_nonneg s) (sq_nonneg (r i)))]

theorem sampleLog_lower (hr : ∀ i, -1 < r i) (hR : ∀ i, |r i| ≤ R)
    (hw : w ∈ Icc (0 : ℝ) (1 / 2)) :
    w * sampleScore r - (1 / 2 + 4 * w * R) * (w ^ 2 * observedInfo r) ≤ sampleLog r w := by
  unfold sampleScore observedInfo sampleLog
  rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_le_sum fun i _ => ?_
  have he : -(1 / 2) ≤ w * r i := by
    linarith only [hw.2, mul_le_mul_of_nonneg_left (hr i).le hw.1]
  have hh := (abs_le.mp (score_cell_error hw.1 le_rfl he (u := 0))).1
  have hc := mul_le_mul_of_nonneg_left (hR i)
    (mul_nonneg (pow_nonneg hw.1 3) (sq_nonneg (r i)))
  rw [pow_succ |r i| 2, sq_abs] at hh
  linarith only [hh, hc]

end Rati.SLT.Switch
