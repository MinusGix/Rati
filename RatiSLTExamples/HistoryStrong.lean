/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Cumulative
import RatiSLTExamples.HistoryRisk

/-!
# Strong recovery of the reward at every subcritical or critical speed

The error of each integer count is controlled by differences of
prefix sums of the same centered weighted process. This gives almost
sure consistency on one history, including the critical exponent.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open BinaryRegression Filter Finset MeasureTheory
open scoped Topology

def noise (w : ℝ × ℝ) (a : ℕ → Bool) (n : ℕ) :=
  ∑ i ∈ range n, decay (1 / 2) (i + 1) *
    (sign (a i) - Real.tanh (decay w.2 (i + 1) * w.1))

theorem early_noise (w : ℝ × ℝ) (a : ℕ → Bool) (n : ℕ) :
    projection (predictor n w) (early n) (fun i => a i) = noise w a (cut n) := by
  rw [projection, noise, ← prefix_sum ((cut_le n).trans (Nat.sqrt_le_self n))]
  refine sum_congr rfl fun i _ => ?_
  simp only [early, predictor, exposure, cumulative]
  split <;> simp

theorem late_noise (w : ℝ × ℝ) (a : ℕ → Bool) (n : ℕ) :
    projection (predictor n w) (late n) (fun i => a i) = noise w a n - noise w a n.sqrt := by
  rw [projection, noise, noise, ← suffix_sum (Nat.sqrt_le_self n)]
  refine sum_congr rfl fun i _ => ?_
  simp only [late, predictor, exposure, cumulative]
  split <;> simp

theorem slope_atTop : Tendsto slope atTop atTop :=
  logSize_atTop.const_mul_atTop (div_pos curvature_pos (by norm_num))

theorem prefix_negligible {f : ℕ → ℝ}
    (hf : Tendsto (fun n => f n / (harmonic n : ℝ)) atTop (𝓝 0))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hle : ∀ n, m n ≤ n) :
    Tendsto (fun n => f (m n) / slope n) atTop (𝓝 0) := by
  have h := ((hf.comp hm).abs.mul_const (12 / curvature))
  rw [abs_zero, zero_mul] at h
  rw [tendsto_zero_iff_abs_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h
    (Eventually.of_forall fun _ => abs_nonneg _) ?_
  filter_upwards [logSize_atTop.eventually (eventually_ge_atTop 4),
    (logSize_atTop.comp hm).eventually (eventually_gt_atTop 0)] with n hn hm'
  have hp : 0 < (harmonic (m n) : ℝ) := hm'.trans_le (log_add_one_le_harmonic _)
  have he : (harmonic (m n) : ℝ) ≤ 2 * logSize n :=
    (harmonic_upper _).trans (by linarith only [hn, logSize_mono (hle n)])
  have hc := curvature_pos
  have hl := slope_pos hn
  simp only [Function.comp_apply, abs_div, abs_of_pos hp, abs_of_pos hl]
  rw [div_mul_eq_mul_div, div_le_div_iff₀ hl hp, slope]
  field_simp
  nlinarith only [mul_le_mul_of_nonneg_left he (abs_nonneg (f (m n)))]

theorem recover_of_noise {w : ℝ × ℝ} (hw : w ∈ domain) (a : ℕ → Bool)
    (h : Tendsto (fun n => noise w a n / (harmonic n : ℝ)) atTop (𝓝 0)) :
    Tendsto (fun n => rule n (fun i => a i)) atTop (𝓝 w.1) := by
  have h₁ := prefix_negligible h cut_atTop
    (fun n => (cut_le n).trans (Nat.sqrt_le_self n))
  have h₂ := (prefix_negligible h tendsto_id (fun _ => le_rfl)).sub
    (prefix_negligible h nat_sqrt_atTop Nat.sqrt_le_self)
  have ht := (((h₂.pow 2).add (h₁.pow 2)).add
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp slope_atTop))).const_mul 2
  norm_num at ht
  have hz : Tendsto (fun n => (rule n (fun i => a i) - w.1) ^ 2) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1, logSize_atTop.eventually (eventually_ge_atTop 4)]
      with n hn hl
    refine (rule_error hn hl hw _).trans_eq ?_
    rw [Fintype.sum_bool, show weights n true = late n from rfl,
      show weights n false = early n from rfl, early_noise, late_noise]
    simp only [← sub_div, div_pow, add_div, mul_div_assoc]
  rw [tendsto_iff_norm_sub_tendsto_zero]
  simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, Real.norm_eq_abs] using hz.sqrt

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {w : ℝ × ℝ}

theorem ae_recovery (hw : w ∈ domain)
    (hX : IsProbeSample P (fun i => decay w.2 (i + 1)) w.1 X) :
    ∀ᵐ ω ∂P, Tendsto (fun n => rule n (fun i => X i ω)) atTop (𝓝 w.1) := by
  have ht := hX.ae_projection_div_strength
    ((cumulative_decay_diverges_iff (1 / 2)).mpr le_rfl)
  simp_rw [strength_critical_cumulative] at ht
  exact ht.mono fun ω h => recover_of_noise hw (fun i => X i ω) h

end Rati.SLT.DiscountProbe.Ages
