/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ScaleIdentity
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals

/-!
# Mixing likelihoods over logarithmic scales

At scale t ≥ 0 a likelihood F sees the signal exp(t) x. Uniformly
integrable domination in the signal coordinate implies exponential
decay after averaging over x. This controls the tail when the range
of observed scales grows.
-/

noncomputable section
namespace Rati.SLT.LogScale

open MeasureTheory Set Filter
open scoped Topology

private abbrev U := Icc (-1 : ℝ) 1

variable {g F E : ℝ → ℝ}

def sectionMass (g F : ℝ → ℝ) (t : ℝ) := ∫ x in U, g x * F (Real.exp t * x)

def mass (g F : ℝ → ℝ) := ∫ t in Ioi (0 : ℝ), sectionMass g F t

theorem continuous_sectionMass (hg : Continuous g) (hF : Continuous F) :
    Continuous (sectionMass g F) := by
  have he : sectionMass g F = fun t => ∫ x in (-1 : ℝ)..1, g x * F (Real.exp t * x) := by
    ext t
    rw [sectionMass, intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      ← integral_Icc_eq_integral_Ioc]
  rw [he]
  exact intervalIntegral.continuous_parametric_intervalIntegral_of_continuous
    (f := fun t x => g x * F (Real.exp t * x)) (by unfold Function.uncurry; fun_prop)
    continuous_const

theorem sectionMass_bound (hg : ∀ x ∈ U, |g x| ≤ 1)
    (he : Continuous E) (hi : Integrable E) (h : ∀ u, |F u| ≤ E u) (t : ℝ) :
    ‖sectionMass g F t‖ ≤ Real.exp (-t) * ∫ u, E u := by
  have hp := Real.exp_pos t
  have hj : Continuous (fun x => E (Real.exp t * x)) := by fun_prop
  refine (norm_integral_le_of_norm_le hj.integrableOn_Icc ?_).trans ?_
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hg x hx)).trans (h _)
  · rw [Real.exp_neg, le_inv_mul_iff₀ hp, integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num : (-1 : ℝ) ≤ 1),
      intervalIntegral.mul_integral_comp_mul_left, mul_neg_one, mul_one,
      intervalIntegral.integral_of_le (neg_le_self hp.le)]
    exact setIntegral_le_integral hi (Eventually.of_forall fun u => (abs_nonneg _).trans (h u))

theorem sectionMass_integrable (hg : Continuous g) (hb : ∀ x ∈ U, |g x| ≤ 1)
    (hF : Continuous F) (he : Continuous E) (hi : Integrable E) (h : ∀ u, |F u| ≤ E u) :
    IntegrableOn (sectionMass g F) (Ioi 0) :=
  ((integrableOn_exp_neg_Ioi 0).mul_const (∫ u, E u)).mono'
    (continuous_sectionMass hg hF).aestronglyMeasurable
    (Eventually.of_forall (sectionMass_bound hb he hi h))

theorem sectionMass_zero (hb : ∀ x ∈ U, |g x| ≤ 1) (he : Continuous E)
    (hi : Integrable E) (h : ∀ u, |F u| ≤ E u) :
    Tendsto (sectionMass g F) atTop (𝓝 0) := by
  rw [tendsto_zero_iff_norm_tendsto_zero]
  have ht := (Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot).mul_const (∫ u, E u)
  rw [zero_mul] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => norm_nonneg _) (sectionMass_bound hb he hi h)

variable {ι : Type*} {l : Filter ι} [l.IsCountablyGenerated] {A : ι → ℝ → ℝ}

theorem sectionMass_limit (hg : Continuous g) (hb : ∀ x ∈ U, |g x| ≤ 1)
    (he : Continuous E) (hc : ∀ᶠ i in l, Continuous (A i))
    (h : ∀ᶠ i in l, ∀ u, |A i u| ≤ E u)
    (ht : ∀ u, Tendsto (fun i => A i u) l (𝓝 (F u))) (t : ℝ) :
    Tendsto (fun i => sectionMass g (A i) t) l (𝓝 (sectionMass g F t)) := by
  have hj : Continuous (fun x => E (Real.exp t * x)) := by fun_prop
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hj.integrableOn_Icc ?_
  · filter_upwards [hc] with i hi
    exact (show Continuous (fun x => g x * A i (Real.exp t * x)) by fun_prop).aestronglyMeasurable
  · filter_upwards [h] with i hi
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    rw [Real.norm_eq_abs, abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hb x hx)).trans (hi _)
  · exact Eventually.of_forall fun x => (ht _).const_mul _

/-- The weight may include a moving cutoff in the log scale. -/
theorem weighted_limit {w : ι → ℝ → ℝ} {M c : ℝ}
    (hg : Continuous g) (hb : ∀ x ∈ U, |g x| ≤ 1)
    (he : Continuous E) (hi : Integrable E) (hc : ∀ᶠ i in l, Continuous (A i))
    (h : ∀ᶠ i in l, ∀ u, |A i u| ≤ E u)
    (ht : ∀ u, Tendsto (fun i => A i u) l (𝓝 (F u)))
    (hw : ∀ᶠ i in l, Measurable (w i))
    (hm : ∀ᶠ i in l, ∀ t > 0, |w i t| ≤ M)
    (hw' : ∀ t > 0, Tendsto (fun i => w i t) l (𝓝 c)) :
    Tendsto (fun i => ∫ t in Ioi (0 : ℝ), w i t * sectionMass g (A i) t) l
      (𝓝 (c * mass g F)) := by
  unfold mass
  rw [← integral_const_mul]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_
    (((integrableOn_exp_neg_Ioi 0).mul_const (∫ u, E u)).const_mul M) ?_
  · filter_upwards [hw, hc] with i hwi hci
    exact (hwi.mul (continuous_sectionMass hg hci).measurable).aestronglyMeasurable
  · filter_upwards [h, hm] with i hi' hmi
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    rw [norm_mul, Real.norm_eq_abs (w i t)]
    exact mul_le_mul (hmi t ht') (sectionMass_bound hb he hi hi' t) (norm_nonneg _)
      ((abs_nonneg _).trans (hmi t ht'))
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht'
    exact (hw' t ht').mul (sectionMass_limit hg hb he hc h ht t)

/-- Difference of moments on a bounded logarithmic interval. -/
theorem finite_identity (hF : Continuous F) {k j : ℕ} (hk : Even k) (hj : Even j) (t : ℝ) :
    sectionMass (fun x => x ^ k) F 0 - sectionMass (fun x => x ^ j) F 0 -
      (sectionMass (fun x => x ^ k) F t - sectionMass (fun x => x ^ j) F t) =
    (k + 1 : ℝ) * (∫ s in 0..t, sectionMass (fun x => x ^ k) F s) -
      (j + 1 : ℝ) * (∫ s in 0..t, sectionMass (fun x => x ^ j) F s) := by
  have hs := ScaleIdentity.scale_integral hF hk hj (Real.exp_pos (-1)) 0 t
  simp only [Real.log_exp, ← Real.exp_mul, neg_mul_neg, one_mul, neg_one_mul] at hs
  unfold sectionMass
  unfold ScaleIdentity.numerator at hs
  linarith only [hs]

/-- At infinite upper scale the only surviving boundary is the
initial one. The conclusion relates log-scale mixtures of even moments
to ordinary moments on the original unit interval. -/
theorem even_identity (hF : Continuous F) (he : Continuous E)
    (hi : Integrable E) (h : ∀ u, |F u| ≤ E u) {k j : ℕ} (hk : Even k) (hj : Even j) :
    (k + 1 : ℝ) * mass (fun x => x ^ k) F - (j + 1 : ℝ) * mass (fun x => x ^ j) F =
    sectionMass (fun x => x ^ k) F 0 - sectionMass (fun x => x ^ j) F 0 := by
  have hb (m : ℕ) : ∀ x ∈ U, |x ^ m| ≤ 1 := by
    intro x hx
    rw [abs_pow]
    exact pow_le_one₀ (abs_nonneg _) (abs_le.mpr hx)
  let A m := sectionMass (fun x => x ^ m) F
  have ha (m : ℕ) : Tendsto (A m) atTop (𝓝 0) := sectionMass_zero (hb m) he hi h
  have hL (m : ℕ) :=
    intervalIntegral_tendsto_integral_Ioi (b := fun t : ℝ => t) 0
      (sectionMass_integrable (by fun_prop) (hb m) hF he hi h) tendsto_id
  have ht := ((hL k).const_mul (k + 1 : ℝ)).sub ((hL j).const_mul (j + 1 : ℝ))
  have hv := ((ha k).sub (ha j)).const_sub (A k 0 - A j 0)
  rw [sub_zero, sub_zero] at hv
  refine tendsto_nhds_unique ht (hv.congr fun t => ?_)
  exact finite_identity hF hk hj t

end Rati.SLT.LogScale
