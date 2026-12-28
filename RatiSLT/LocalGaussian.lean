/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ProbePowers
import RatiSLT.WeakDesign
import RatiSLT.LogGaussian

/-! # An explicit normal approximation at zero signal

Write t = 2 + B and use the local coordinate u = √t x. The quadratic
exponential tilt approximates the likelihood ratio, including the
truncation at the endpoints of the original reward interval.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {M z u : ℝ}

def time (d : ι → ℝ) := 2 + strength d
def root (d : ι → ℝ) := Real.sqrt (time d)
def tilt (d : ι → ℝ) (a : ι → Bool) := score d 0 a / root d

/-- The likelihood ratio in local coordinates at any real score tilt. -/
def weight (d : ι → ℝ) (z : ℝ) : ℝ → ℝ :=
  {u | |u| ≤ root d}.indicator
    (fun u => Real.exp (z * u - divergence d 0 (u / root d)))

theorem time_pos (d : ι → ℝ) : 0 < time d :=
  add_pos_of_pos_of_nonneg zero_lt_two (strength_nonneg _)

theorem root_pos (d : ι → ℝ) : 0 < root d := Real.sqrt_pos.mpr (time_pos _)

theorem root_sq (d : ι → ℝ) : root d ^ 2 = time d := Real.sq_sqrt (time_pos d).le

theorem local_scale (d : ι → ℝ) (u : ℝ) :
    time d * (u / root d) ^ 2 = u ^ 2 := by
  rw [div_pow, root_sq, mul_div_cancel₀ _ (time_pos d).ne']

theorem quadratic (hd : ∀ i, |d i| ≤ 1) (u : ℝ) :
    let D := divergence d 0 (u / root d)
    D ≤ u ^ 2 / 2 ∧ time d * (u ^ 2 / 2 - D) ≤ u ^ 2 + u ^ 4 := by
  intro D
  let v := u / root d
  have he : (2 + strength d) * v ^ 2 = u ^ 2 := local_scale d u
  have h₁ := divergence_upper d 0 v
  rw [sub_zero] at h₁
  have h₂ := (abs_le.mp (divergence_zero_error hd v)).2
  change divergence d 0 v ≤ _ ∧ (2 + strength d) * (u ^ 2 / 2 - divergence d 0 v) ≤ _
  constructor
  · linarith only [h₁, he, sq_nonneg v]
  have h₃ : u ^ 4 = (2 + strength d) ^ 2 * v ^ 4 := by
    rw [show u ^ 4 = (u ^ 2) ^ 2 by ring, ← he]
    ring
  have hp := time_pos d
  unfold time at hp
  linarith only [mul_le_mul_of_nonneg_left h₂ hp.le, he,
    congrArg (fun x => (2 + strength d) * x) he, h₃,
    mul_nonneg hp.le (show 0 ≤ v ^ 4 by positivity), show 0 ≤ u ^ 4 by positivity]

theorem lower (hd : ∀ i, |d i| ≤ 1) (ht : 2 ≤ strength d) (hu : |u| ≤ root d) :
    curvature / 2 * u ^ 2 ≤ divergence d 0 (u / root d) := by
  have hx : |u / root d| ≤ 1 := by
    rw [abs_div, abs_of_pos (root_pos d), div_le_one (root_pos _)]
    exact hu
  have h := (divergence_bounds hd (u := 0) (by simp) hx).1
  rw [sub_zero] at h
  refine le_trans ?_ h
  rw [← local_scale d u, ← mul_assoc, time]
  refine mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)
  linarith only [mul_le_mul_of_nonneg_left ht curvature_pos.le]

theorem measurable_weight (d : ι → ℝ) (z : ℝ) : Measurable (weight d z) := by
  have hm := measurable_divergence (f := fun u => u / root d) (by fun_prop) d 0
  exact Real.measurable_exp.comp ((measurable_const.mul measurable_id').sub hm) |>.indicator
    (measurableSet_le measurable_id'.abs measurable_const)

theorem kernel_envelope (hz : |z| ≤ M) (u : ℝ) :
    |LogScale.kernel z u| ≤ LogScale.envelope (curvature / 2) M u := by
  have hc : curvature ≤ 1 := curvature_le_half.trans (by norm_num)
  exact LogScale.envelope_bound (half_pos curvature_pos) hz
    (by linarith only [mul_le_mul_of_nonneg_right hc (sq_nonneg u)])

theorem weight_error (hd : ∀ i, |d i| ≤ 1) (ht : 2 ≤ strength d)
    (hz : |z| ≤ M) (u : ℝ) :
    time d * |weight d z u - LogScale.kernel z u| ≤
      (u ^ 2 + u ^ 4) * LogScale.envelope (curvature / 2) M u := by
  have ht' := time_pos d
  by_cases hu : |u| ≤ root d
  · let D := divergence d 0 (u / root d)
    let L := Real.exp (z * u - D)
    have hp : 0 < L := Real.exp_pos _
    have he : L ≤ LogScale.envelope (curvature / 2) M u :=
      (le_abs_self L).trans (LogScale.envelope_bound (half_pos curvature_pos) hz (lower hd ht hu))
    have hh : weight d z u = L := Set.indicator_of_mem hu _
    have h₁ : LogScale.kernel z u ≤ L :=
      Real.exp_le_exp.mpr (sub_le_sub_left (quadratic hd u).1 _)
    have h₂ : L - LogScale.kernel z u ≤ (u ^ 2 / 2 - D) * L := by
      have hk : Real.exp (D - u ^ 2 / 2) * L = LogScale.kernel z u := by
        unfold LogScale.kernel L
        rw [← Real.exp_add]
        congr 1
        ring
      linarith only [hk, mul_le_mul_of_nonneg_right (Real.add_one_le_exp (D - u ^ 2 / 2)) hp.le]
    rw [hh, abs_of_nonneg (sub_nonneg.mpr h₁)]
    refine (mul_le_mul_of_nonneg_left h₂ ht'.le).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul (quadratic hd u).2 he hp.le (by positivity)
  · have hs : time d ≤ u ^ 2 := by
      have he := pow_le_pow_left₀ (root_pos d).le (le_of_not_ge hu) 2
      rwa [root_sq, sq_abs] at he
    rw [weight, Set.indicator_of_notMem hu, zero_sub, abs_neg]
    exact mul_le_mul (hs.trans (le_add_of_nonneg_right (by positivity)))
      (kernel_envelope hz _) (abs_nonneg _) (by positivity)

end Rati.SLT.DiscountProbe.Local
