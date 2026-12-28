/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScoreRate
import RatiSLTExamples.JointFit
import RatiSLTExamples.HistoryStrong

/-!
# A simultaneous almost sure rate from the integer messages

The fitted signal and the signal-weighted speed error (on the log n
scale) are both little-o of log log n / sqrt(log n). This is an envelope
for pointwise recovery, not a claim of an optimal almost sure rate.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Ages

open BinaryRegression Filter Finset MeasureTheory
open scoped Topology

def radius (n : ℕ) := noiseNorm (harmonic n) / slope n

theorem harmonic_top : Tendsto (fun n : ℕ => (harmonic n : ℝ)) atTop atTop :=
  tendsto_atTop_mono (fun n => log_add_one_le_harmonic n) logSize_atTop

theorem harmonic_nn (n : ℕ) : 0 ≤ (harmonic n : ℝ) := by
  rw [← strength_critical_cumulative]
  exact strength_nonneg _

theorem harmonic_increasing : Monotone (fun n : ℕ => (harmonic n : ℝ)) := by
  refine monotone_nat_of_le_succ fun n => ?_
  simp only [← strength_critical_cumulative, strength_cumulative, sum_range_succ]
  exact le_add_of_nonneg_right (sq_nonneg _)

theorem radius_zero : Tendsto radius atTop (𝓝 0) :=
  prefix_negligible (f := fun n => noiseNorm (harmonic n)) (noiseNorm_small.comp harmonic_top)
    tendsto_id (fun _ => le_rfl)

theorem radius_pos {n : ℕ} (hl : 4 ≤ logSize n) : 0 < radius n :=
  div_pos (noiseNorm_pos (harmonic_nn n)) (slope_pos hl)

private theorem noise_prefix {f : ℕ → ℝ}
    (hf : Tendsto (fun n => f n / noiseNorm (harmonic n)) atTop (𝓝 0))
    {m : ℕ → ℕ} (hm : Tendsto m atTop atTop) (hle : ∀ n, m n ≤ n) :
    Tendsto (fun n => f (m n) / noiseNorm (harmonic n)) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_abs_tendsto_zero]
  have ht := (hf.comp hm).abs
  rw [abs_zero] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => abs_nonneg _) fun n => ?_
  simp only [Function.comp_apply, abs_div, abs_of_pos (noiseNorm_pos (harmonic_nn _))]
  exact div_le_div_of_nonneg_left (abs_nonneg _) (noiseNorm_pos (harmonic_nn _))
    (noiseNorm_mono (harmonic_nn _) (harmonic_increasing (hle n)))

theorem joint_of_noise {w : ℝ × ℝ} (hw : w ∈ domain) (a : ℕ → Bool)
    (h : Tendsto (fun n => noise w a n / noiseNorm (harmonic n)) atTop (𝓝 0)) :
    Tendsto (fun n => jointGap n w (jointEstimate n fun i => a i) / radius n)
      atTop (𝓝 0) := by
  have h₁ := noise_prefix h cut_atTop
    (fun n => (cut_le n).trans (Nat.sqrt_le_self n))
  have h₂ := h.sub (noise_prefix h nat_sqrt_atTop Nat.sqrt_le_self)
  have ht := (((h₂.pow 2).add (h₁.pow 2)).add
    ((tendsto_const_nhds (x := (2 : ℝ))).div_atTop
      ((tendsto_pow_atTop (α := ℝ) (by decide : 2 ≠ 0)).comp
        (noiseNorm_atTop.comp harmonic_top)))).const_mul 128
  norm_num at ht
  have hz : Tendsto (fun n => (jointGap n w (jointEstimate n fun i => a i) / radius n) ^ 2)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht
      (Eventually.of_forall fun _ => sq_nonneg _) ?_
    filter_upwards [eventually_ge_atTop 1, logSize_atTop.eventually (eventually_ge_atTop 4)]
      with n hn hl
    rw [div_pow]
    refine (div_le_div_of_nonneg_right (fitOn_error compact_domain domain_nonempty
      (fun _ hv => hv) hn hl hw (fun i => a i)) (sq_nonneg _)).trans_eq ?_
    rw [Fintype.sum_bool, show weights n true = late n from rfl,
      show weights n false = early n from rfl, early_noise, late_noise, radius]
    have hp := noiseNorm_pos (harmonic_nn n)
    have hs := slope_pos hl
    simp only [← sub_div, div_pow]
    field_simp
  rw [tendsto_zero_iff_abs_tendsto_zero]
  simpa only [Real.sqrt_zero, Real.sqrt_sq_eq_abs, Function.comp_def] using hz.sqrt

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ℕ → Ω → Bool} {w : ℝ × ℝ}

theorem ae_joint_rate (hw : w ∈ domain)
    (hX : IsProbeSample P (fun i => decay w.2 (i + 1)) w.1 X) :
    ∀ᵐ ω ∂P, Tendsto (fun n => jointGap n w (jointEstimate n fun i => X i ω) / radius n)
      atTop (𝓝 0) := by
  have ht := hX.ae_projection_rate
    ((cumulative_decay_diverges_iff (1 / 2)).mpr le_rfl)
  simp_rw [strength_critical_cumulative] at ht
  exact ht.mono fun ω h => joint_of_noise hw (fun i => X i ω) h

theorem ae_joint_bound (hw : w ∈ domain)
    (hX : IsProbeSample P (fun i => decay w.2 (i + 1)) w.1 X) :
    ∀ᵐ ω ∂P, ∀ᶠ n in atTop, jointGap n w (jointEstimate n fun i => X i ω) < radius n := by
  filter_upwards [ae_joint_rate hw hX] with ω hω
  filter_upwards [hω.eventually (gt_mem_nhds zero_lt_one),
    logSize_atTop.eventually (eventually_ge_atTop 4)] with n hn hl
  exact (div_lt_one (radius_pos hl)).mp hn

end Rati.SLT.DiscountProbe.Ages
