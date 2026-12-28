/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CalibrationTransfer

/-!
# Weak assumed designs under an alternative action law

If the learner's sum of squared multipliers vanishes, its weighted sign
statistic becomes deterministic. An incorrect model can leave a nonzero
mean in that statistic. The limit is an exponential tilt of the prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Calibration

open BinaryRegression MeasureTheory Filter Set
open scoped Topology ENNReal

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W} {f g : W → ℝ}

def tilt (μ : Measure W) (S : Set W) (g f : W → ℝ) (z : ℝ) :=
  posteriorMean μ S g (fun w => Real.exp (z * f w))

theorem tilt_zero :
    tilt μ S g f 0 = posteriorMean μ S g (fun _ => 1) := by simp [tilt]

variable {ι : Type*} [Fintype ι] {d : ι → ℝ} {z : ℝ}

theorem tilt_bound (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (z : ℝ) :
    |designCost μ S g f d a - tilt μ S g f z| ≤
      Real.exp (2 * (|projection 0 d a - z| + strength d / 2)) - 1 := by
  have hn := strength_nonneg d
  rw [designCost_eq_exp _ _ _ _ _ _ 0]
  refine posteriorMean_exp_stability hS hμ hp hg hg'
    ((measurable_const.mul (hf.sub_const _)).sub (measurable_divergence hf _ _))
    (measurable_const.mul hf) (M := |z|) ?_ (by positivity) ?_
  · intro w hw
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb w hw)
  intro w hw
  have hx := hb w hw
  obtain ⟨hl, hh⟩ := divergence_bounds hd (by norm_num : |(0 : ℝ)| ≤ 1) hx
  rw [sub_zero] at hl hh
  rw [sub_zero, sub_right_comm, ← sub_mul, ← projection_zero]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) hx
  · have := curvature_pos
    rw [abs_of_nonneg ((by positivity : 0 ≤ curvature * strength d * f w ^ 2).trans hl)]
    exact hh.trans (div_le_div_of_nonneg_right (mul_le_of_le_one_right hn
      (by simpa using pow_le_pow_left₀ (abs_nonneg _) hx 2)) (by norm_num))

private theorem tilt_unit (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    (hd : ∀ i, |d i| ≤ 1) (a : ι → Bool) (z : ℝ) :
    |designCost μ S g f d a - tilt μ S g f z| ≤ 1 := by
  have ht : tilt μ S g f z ∈ Icc (0 : ℝ) 1 := by
    refine posteriorMean_exp_mem hS hp hg hg'
      (integrableOn_exp_of_le hS hμ (measurable_const.mul hf) (M := |z|) fun w hw => ?_)
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hb w hw)
  have hx : designCost μ S g f d a ∈ Icc (0 : ℝ) 1 := by
    rw [designCost_eq_exp _ _ _ _ _ _ 0]
    refine posteriorMean_exp_mem hS hp hg hg' (integrableOn_exp_of_le hS hμ
      ((measurable_const.mul (hf.sub_const _)).sub (measurable_divergence hf _ _))
      (M := 2 * |score d 0 a| + 2 * strength d) fun w hw => ?_)
    exact (le_abs_self _).trans (logRatio_bound hd (by norm_num) (hb _ hw) a)
  exact abs_le.mpr ⟨by linarith only [hx.1, ht.2], by linarith only [ht.1, hx.2]⟩

variable {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, DecidableEq (I n)]
  {D : ∀ n, I n → ℝ} {V : ∀ n, I n → ℝ}

theorem tilt_limit (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hp : 0 < μ S)
    (hg : Measurable g) (hg' : ∀ w ∈ S, g w ∈ Icc (0 : ℝ) 1)
    (hf : Measurable f) (hb : ∀ w ∈ S, |f w| ≤ 1)
    (hd : ∀ n i, |D n i| ≤ 1) (hB : Tendsto (fun n => strength (D n)) atTop (𝓝 0))
    (hm : Tendsto (fun n => drift (V n) (D n)) atTop (𝓝 z)) :
    Tendsto (fun n => deviation (V n) (designCost μ S g f (D n)) (tilt μ S g f z))
      atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun b hb => Eventually.of_forall fun n => hb.trans_le
    (Finset.sum_nonneg fun a _ => mul_nonneg ((law _).nonneg _) (abs_nonneg _)), ?_⟩
  intro ε hε
  let δ := Real.log (ε / 2 + 1) / 6
  have hδ : 0 < δ := div_pos (Real.log_pos (by linarith)) (by norm_num)
  have ht := hB.div_const (δ ^ 2)
  rw [zero_div] at ht
  have hc := tendsto_iff_dist_tendsto_zero.mp hm
  filter_upwards [ht.eventually (gt_mem_nhds (half_pos hε)), hB.eventually (gt_mem_nhds hδ),
    hc.eventually (gt_mem_nhds hδ)] with n hn h₁ h₂
  rw [Real.dist_eq] at h₂
  have h (a) : |designCost μ S g f (D n) a - tilt μ S g f z| ≤
      ε / 2 + projection (V n) (D n) a ^ 2 * (δ ^ 2)⁻¹ := by
    rcases le_total |projection (V n) (D n) a| δ with hx | hx
    · refine le_add_of_le_of_nonneg
        ((tilt_bound hS hμ hp hg hg' hf hb (hd n) a z).trans ?_) (by positivity)
      rw [sub_le_iff_le_add, ← Real.log_le_log_iff (Real.exp_pos _) (by positivity),
        Real.log_exp, projection_shift (V n), add_sub_assoc]
      have hs := (abs_add_le _ _).trans (add_le_add hx h₂.le)
      change strength (D n) < δ at h₁
      unfold δ at h₁ hs
      linarith only [hs, h₁, strength_nonneg (D n)]
    · refine le_add_of_nonneg_of_le (half_pos hε).le
        ((tilt_unit hS hμ hp hg hg' hf hb (hd n) a z).trans ?_)
      rw [← div_eq_mul_inv, one_le_div (by positivity)]
      exact (pow_le_pow_left₀ hδ.le hx 2).trans_eq (sq_abs _)
  have he := (law (V n)).expect_mono h
  rw [Rati.Learning.ProbDist.expect_add, Rati.Learning.ProbDist.expect_const,
    Rati.Learning.ProbDist.expect_mul_const, ← div_eq_mul_inv] at he
  have hv := div_le_div_of_nonneg_right (projection_moment_le (V n) (D n)) (sq_nonneg δ)
  refine he.trans_lt ?_
  change strength (D n) / δ ^ 2 < ε / 2 at hn
  linarith only [hv, hn]

end Rati.SLT.DiscountProbe.Calibration
