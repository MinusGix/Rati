/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LogMomentRate

/-! # Asymmetric logarithmic bounds

Track positive and negative deviations separately against a common
random variable D. A very small denominator and a very large numerator
have different costs. Keeping separate coefficients matters at the
threshold for a dataset-averaged rate.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory Filter

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {Y Z D : ℕ → Ω → ℝ} {r s : ℕ → ℝ} {a b c d p q : ℝ}

structure HasLogBounds (P : Measure Ω) (Y : ℕ → Ω → ℝ) (r : ℕ → ℝ)
    (D : ℕ → Ω → ℝ) (a b : ℝ) : Prop where
  scale : ∀ᶠ n in atTop, 0 < r n
  positive : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, 0 < Y n ω
  measured : ∀ᶠ n in atTop, AEMeasurable (Y n) P
  bound : ∃ M : ℝ, ∀ᶠ n in atTop, ∀ᵐ ω ∂P,
    -M - a * D n ω ≤ Real.log (Y n ω) - Real.log (r n) ∧
    Real.log (Y n ω) - Real.log (r n) ≤ M + b * D n ω

namespace HasLogBounds

theorem div (hy : HasLogBounds P Y r D a b) (hz : HasLogBounds P Z s D c d) :
    HasLogBounds P (fun n ω => Y n ω / Z n ω) (fun n => r n / s n) D (a + d) (b + c) := by
  obtain ⟨M, hM⟩ := hy.bound
  obtain ⟨N, hN⟩ := hz.bound
  refine ⟨(hy.scale.and hz.scale).mono fun _ hn => div_pos hn.1 hn.2, ?_,
    (hy.measured.and hz.measured).mono fun _ hn => hn.1.div hn.2, M + N, ?_⟩
  · filter_upwards [hy.positive, hz.positive] with n hn hm
    exact (hn.and hm).mono fun _ hω => div_pos hω.1 hω.2
  · filter_upwards [hy.scale, hz.scale, hy.positive, hz.positive, hM, hN] with n hr hs hn hm h₁ h₂
    filter_upwards [hn, hm, h₁, h₂] with ω hy' hz' h₃ h₄
    rw [Real.log_div hy'.ne' hz'.ne', Real.log_div hr.ne' hs.ne']
    constructor <;> linarith

theorem moment (h : HasLogBounds P Y r D a a) (hd : BoundedExpMoment P D p)
    (hq : 0 < q) (he : q * a = p) :
    HasLogMomentRate P Y r q := by
  obtain ⟨M, hM⟩ := h.bound
  refine ⟨h.scale, h.positive, h.measured, hd.of_le (C := q * M) hq ?_ ?_⟩
  · filter_upwards [h.measured] with n hn
    exact ((Real.measurable_log.comp_aemeasurable hn).sub aemeasurable_const).abs
  · filter_upwards [hM] with n hn
    filter_upwards [hn] with ω hω
    rw [← he, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (abs_le.mpr ⟨by linarith, hω.2⟩) hq.le

/-- The lower side alone controls inverse powers of relative evidence. -/
theorem inverse (h : HasLogBounds P Y r D a b) (hd : BoundedExpMoment P D p)
    (hq : 0 < q) (he : q * a = p) :
    BoundedExpMoment P (fun n ω => Real.log (r n) - Real.log (Y n ω)) q := by
  obtain ⟨M, hM⟩ := h.bound
  refine hd.of_le (C := q * M) hq ?_ ?_
  · filter_upwards [h.measured] with n hn
    exact aemeasurable_const.sub (Real.measurable_log.comp_aemeasurable hn)
  · filter_upwards [hM] with n hn
    filter_upwards [hn] with ω hω
    rw [← he, mul_assoc, ← mul_add]
    exact mul_le_mul_of_nonneg_left (by linarith) hq.le

end HasLogBounds

/-- Control of both sides from a likelihood comparison. -/
theorem logBounds_of_comparison (hr : ∀ᶠ n in atTop, 0 < r n)
    (hm : ∀ᶠ n in atTop, AEMeasurable (Y n) P)
    {A B : ℝ} (hA : 0 < A) (hB : 0 < B)
    (he : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, Real.exp (-(a * D n ω)) * A * r n ≤ Y n ω ∧
      Y n ω ≤ Real.exp (b * D n ω) * B * r n) :
    HasLogBounds P Y r D a b := by
  have hy : ∀ᶠ n in atTop, ∀ᵐ ω ∂P, 0 < Y n ω := by
    filter_upwards [he, hr] with n hn hr'
    exact hn.mono fun _ hω => (mul_pos (mul_pos (Real.exp_pos _) hA) hr').trans_le hω.1
  refine ⟨hr, hy, hm, max (-Real.log A) (Real.log B), ?_⟩
  filter_upwards [he, hr, hy] with n hn hr' hp
  filter_upwards [hn, hp] with ω hω hpos
  have hl := Real.log_le_log (by positivity) hω.1
  have hu := Real.log_le_log hpos hω.2
  rw [Real.log_mul (by positivity) hr'.ne', Real.log_mul (Real.exp_pos _).ne' hA.ne',
    Real.log_exp] at hl
  rw [Real.log_mul (by positivity) hr'.ne', Real.log_mul (Real.exp_pos _).ne' hB.ne',
    Real.log_exp] at hu
  constructor
  · linarith [le_max_left (-Real.log A) (Real.log B)]
  · linarith [le_max_right (-Real.log A) (Real.log B)]

end Rati.SLT
