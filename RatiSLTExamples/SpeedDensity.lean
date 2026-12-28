/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.LocalSpeed

/-!
# The critical window of a speed density

In coordinates t = (1/2 - α) log n the moving domain grows to the
whole positive half-line. The density converges locally to its left
limit at the upper endpoint. No regularity in the interior is needed.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open Filter MeasureTheory Set LogScale
open scoped Topology ENNReal

/-- Speed prior supported on [a, 1/2], with bounded density that is
continuous from the left and strictly positive at 1/2. -/
structure CriticalPrior (μ : Measure ℝ) (a : ℝ) (p : ℝ → ℝ) : Prop where
  lower : 0 ≤ a
  upper : a < 1 / 2
  measurable : Measurable p
  nonnegative : ∀ x ∈ Icc a (1 / 2), 0 ≤ p x
  bounded : ∃ M, ∀ x ∈ Icc a (1 / 2), p x ≤ M
  edge : ContinuousWithinAt p (Icc a (1 / 2)) (1 / 2)
  positive : 0 < p (1 / 2)
  density : μ = (volume.restrict (Icc a (1 / 2))).withDensity (fun x => ENNReal.ofReal (p x))

variable {μ : Measure ℝ} {a t : ℝ} {p : ℝ → ℝ} {n : ℕ}

theorem uniform_critical (ha : 0 ≤ a) (hb : a < 1 / 2) :
    CriticalPrior (uniformSpeed hb) a (fun _ => (1 / 2 - a)⁻¹) where
  lower := ha
  upper := hb
  measurable := measurable_const
  nonnegative _ _ := (inv_pos.mpr (sub_pos.mpr hb)).le
  bounded := ⟨_, fun _ _ => le_rfl⟩
  edge := continuousWithinAt_const
  positive := inv_pos.mpr (sub_pos.mpr hb)
  density := by
    rw [withDensity_const, uniformSpeed, ProbabilityTheory.cond, Real.volume_Icc,
      ENNReal.ofReal_inv_of_pos (sub_pos.mpr hb)]

theorem CriticalPrior.integral (h : CriticalPrior μ a p) (f : ℝ → ℝ) :
    (∫ α, f α ∂μ) = ∫ α in a..(1 / 2), p α * f α := by
  rw [h.density, integral_withDensity_eq_integral_toReal_smul h.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top),
    intervalIntegral.integral_of_le h.upper.le, ← integral_Icc_eq_integral_Ioc]
  refine setIntegral_congr_fun measurableSet_Icc fun x hx => ?_
  rw [ENNReal.toReal_ofReal (h.nonnegative x hx), smul_eq_mul]

def cutoff (a : ℝ) (n : ℕ) := Real.log n * (1 / 2 - a)

def speedAt (n : ℕ) (t : ℝ) := -(Real.log n)⁻¹ * t + 1 / 2

def weight (a : ℝ) (p : ℝ → ℝ) (n : ℕ) :=
  (Iic (cutoff a n)).indicator fun t => p (speedAt n t)

theorem cutoff_atTop (ha : a < 1 / 2) : Tendsto (cutoff a) atTop atTop :=
  (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).atTop_mul_const (sub_pos.mpr ha)

theorem log_n_pos (hn : 1 < n) : 0 < Real.log n :=
  Real.log_pos (by exact_mod_cast hn)

theorem speed_end (hn : 1 < n) (a : ℝ) : speedAt n (cutoff a n) = a := by
  have hl := log_n_pos hn
  unfold speedAt cutoff
  rw [neg_mul, ← mul_assoc, inv_mul_cancel₀ hl.ne']
  ring

theorem speedAt_mem (hn : 1 < n) (ht : t ∈ Ioc 0 (cutoff a n)) :
    speedAt n t ∈ Icc a (1 / 2) := by
  have hm : Antitone (speedAt n) := fun _ _ he =>
    add_le_add_left (mul_le_mul_of_nonpos_left he
      (neg_nonpos.mpr (inv_pos.mpr (log_n_pos hn)).le)) _
  exact ⟨(speed_end hn a).symm.le.trans (hm ht.2), (hm ht.1.le).trans (by simp [speedAt])⟩

theorem speed_decay (hn : 1 < n) (t : ℝ) :
    unitScale n * Real.exp t = decay (speedAt n t) n := by
  have hp : (0 : ℝ) < n := by exact_mod_cast (show 0 < n by omega)
  have hl := log_n_pos hn
  unfold unitScale decay speedAt
  rw [Real.rpow_def_of_pos hp, Real.rpow_def_of_pos hp, ← Real.exp_add]
  congr 1
  field_simp
  ring

theorem CriticalPrior.weight_bound (h : CriticalPrior μ a p) :
    ∃ M, ∀ᶠ n in atTop, ∀ t > 0, |weight a p n t| ≤ M := by
  obtain ⟨M, hM⟩ := h.bounded
  refine ⟨M, ?_⟩
  filter_upwards [eventually_gt_atTop 1] with n hn
  intro t ht
  by_cases ht' : t ≤ cutoff a n
  · have he := speedAt_mem hn (show t ∈ Ioc 0 (cutoff a n) from ⟨ht, ht'⟩)
    rw [weight, indicator_of_mem (show t ∈ Iic (cutoff a n) from ht'),
      abs_of_nonneg (h.nonnegative _ he)]
    exact hM _ he
  · rw [weight, indicator_of_notMem (show t ∉ Iic (cutoff a n) from ht'), abs_zero]
    exact h.positive.le.trans (hM _ ⟨h.upper.le, le_rfl⟩)

theorem CriticalPrior.weight_limit (h : CriticalPrior μ a p) (ht : 0 < t) :
    Tendsto (fun n => weight a p n t) atTop (𝓝 (p (1 / 2))) := by
  have he := (cutoff_atTop h.upper).eventually (eventually_ge_atTop t)
  have hc : Tendsto (fun n => speedAt n t) atTop (𝓝[Icc a (1 / 2)] (1 / 2)) := by
    rw [tendsto_nhdsWithin_iff]
    constructor
    · have hl := (Real.tendsto_log_atTop.comp (tendsto_natCast_atTop_atTop (R := ℝ)))
      have h' := (hl.inv_tendsto_atTop.neg.mul_const t).add_const (1 / 2)
      rw [neg_zero, zero_mul, zero_add] at h'
      exact h'
    · filter_upwards [eventually_gt_atTop 1, he] with n hn htn using speedAt_mem hn ⟨ht, htn⟩
  refine (h.edge.tendsto.comp hc).congr' ?_
  filter_upwards [he] with n hn
  exact (indicator_of_mem (show t ∈ Iic (cutoff a n) from hn) (fun u => p (speedAt n u))).symm

theorem speed_integral_rescale (hn : 1 < n) (a : ℝ) (f : ℝ → ℝ) :
    (∫ t in 0..cutoff a n, f (speedAt n t)) =
      Real.log n * ∫ α in a..(1 / 2), f α := by
  have h := intervalIntegral.integral_comp_mul_add (a := 0) (b := cutoff a n) f
    (neg_ne_zero.mpr (inv_ne_zero (log_n_pos hn).ne')) (1 / 2)
  have hs := speed_end hn a
  unfold speedAt at hs
  rw [mul_zero, zero_add, hs, inv_neg, inv_inv, smul_eq_mul,
    intervalIntegral.integral_symm a (1 / 2), neg_mul_neg] at h
  exact h

/-- Unnormalized integral after multiplying the evidence ratio by log n. -/
def integralAt (a : ℝ) (p g : ℝ → ℝ) (n : ℕ) (z : ℝ) :=
  ∫ t in Ioi (0 : ℝ), weight a p n t * sectionMass g (localKernel n z) t

def reportAt (a : ℝ) (p g : ℝ → ℝ) (n : ℕ) (z : ℝ) :=
  integralAt a p g n z / integralAt a p (fun _ => 1) n z

theorem CriticalPrior.rescale (h : CriticalPrior μ a p) (hn : 1 < n)
    (b : Fin n → Bool) (g : ℝ → ℝ) :
    integralAt a p g n (statistic n b) = Real.log n * ∫ α, area b g α ∂μ := by
  have he (t : ℝ) : weight a p n t * sectionMass g (localKernel n (statistic n b)) t =
      (Iic (cutoff a n)).indicator (fun u =>
        p (speedAt n u) * sectionMass g (localKernel n (statistic n b)) u) t := by
    by_cases ht : t ∈ Iic (cutoff a n) <;> simp [weight, ht]
  have ht : 0 ≤ cutoff a n := (mul_pos (log_n_pos hn) (sub_pos.mpr h.upper)).le
  rw [h.integral, ← speed_integral_rescale hn a (fun x => p x * area b g x),
    intervalIntegral.integral_of_le ht, integralAt]
  simp_rw [he]
  rw [integral_indicator measurableSet_Iic, Measure.restrict_restrict measurableSet_Iic,
    Iic_inter_Ioi]
  refine setIntegral_congr_fun measurableSet_Ioc fun t htn => ?_
  have ha := h.lower.trans (speedAt_mem hn htn).1
  refine congrArg (p (speedAt n t) * ·) ?_
  exact setIntegral_congr_fun measurableSet_Icc fun x hx => congrArg (g x * ·)
    (local_relative (by omega : 1 ≤ n) ha b x t (abs_le.mpr hx) (speed_decay hn t)).symm

variable {g : ℝ → ℝ}

theorem CriticalPrior.report_eq [IsProbabilityMeasure μ] (h : CriticalPrior μ a p) (hn : 1 < n)
    (b : Fin n → Bool) (hg : Measurable g) (hb : ∀ x ∈ Icc (-1 : ℝ) 1, g x ∈ Icc (0 : ℝ) 1) :
    fullCost μ uniformReward g n b = reportAt a p g n (statistic n b) := by
  rw [cost_ratio_of_unit b μ hg hb, reportAt, h.rescale hn b, h.rescale hn b,
    mul_div_mul_left _ _ (log_n_pos hn).ne']

end Rati.SLT.DiscountProbe.UnknownSpeed
