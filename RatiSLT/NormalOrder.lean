/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalObservable
import Rati.Learning.WeightedOrder

/-! # Order of even reports after a Gaussian shift

Folding opposite signs gives cosh weights. Their strict likelihood
ratio order implies strict growth in the magnitude of the center
for reports increasing off the origin, even with a singularity there.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open Rati.Learning Real

variable {s t x y : ℝ} {g : ℝ → ℝ}

private theorem strict_ratio (hs : |s| < |t|) (hx : |x| < |y|) :
    cosh (t * x) * cosh (s * y) < cosh (t * y) * cosh (s * x) := by
  have h₁ : cosh (|t| * |x| + |s| * |y|) < cosh (|t| * |y| + |s| * |x|) := by
    rw [cosh_lt_cosh, abs_of_nonneg (by positivity)]
    refine lt_of_lt_of_le ?_ (le_abs_self _)
    linarith only [mul_pos (sub_pos.mpr hs) (sub_pos.mpr hx)]
  have h₂ : cosh (|t| * |x| - |s| * |y|) ≤ cosh (|t| * |y| - |s| * |x|) := by
    rw [cosh_le_cosh]
    refine le_trans (abs_le.mpr ?_) (le_abs_self _)
    constructor
    · linarith only [mul_nonneg (sub_nonneg.mpr hs.le) (add_nonneg (abs_nonneg x) (abs_nonneg y))]
    · linarith only [mul_nonneg (sub_nonneg.mpr hx.le) (add_nonneg (abs_nonneg t) (abs_nonneg s))]
  rw [cosh_add, cosh_add] at h₁
  rw [cosh_sub, cosh_sub] at h₂
  simp only [← abs_mul, Real.cosh_abs] at h₁ h₂
  linarith only [h₁, h₂]

private def pair (z x : ℝ) := LogScale.kernel z x + LogScale.kernel z (-x)

private theorem pair_eq (z x : ℝ) :
    pair z x = (2 * exp (-(x ^ 2 / 2))) * cosh (z * x) := by
  rw [pair, LogScale.kernel, LogScale.kernel, neg_sq, mul_neg, sub_eq_add_neg, sub_eq_add_neg,
    Real.exp_add, Real.exp_add, Real.cosh_eq]
  ring

private theorem pair_lt (hs : |s| < |t|) (hx : |x| < |y|) :
    pair t x * pair s y < pair s x * pair t y := by
  simp only [pair_eq]
  rw [mul_mul_mul_comm, mul_mul_mul_comm (2 * exp _) (cosh (s * x)),
    mul_comm (cosh (s * x))]
  exact mul_lt_mul_of_pos_left (strict_ratio hs hx) (by positivity)

private theorem pair_integral {z : ℝ} (he : ∀ x, g (-x) = g x)
    (hi : Integrable (fun x => g x * LogScale.kernel z x)) :
    Integrable (fun x => g x * pair z x) ∧
      (∫ x, g x * pair z x) = 2 * mass z * ∫ x, g x ∂gaussianReal z 1 := by
  have heq (x) : g x * pair z x =
      g x * LogScale.kernel z x + g (-x) * LogScale.kernel z (-x) := by
    rw [he, pair, mul_add]
  simp_rw [heq]
  refine ⟨hi.add hi.comp_neg, ?_⟩
  rw [integral_add hi hi.comp_neg,
    integral_neg_eq_self (fun x => g x * LogScale.kernel z x),
    kernel_integral_eq, ← two_mul, mul_assoc]

private theorem pair_mass (z : ℝ) :
    Integrable (pair z) ∧ (∫ x, pair z x) = 2 * mass z := by
  have hi := kernel_integrable (z := z) le_rfl (g := 1) measurable_const
    (fun u => by simp [sq_nonneg])
  simpa only [Pi.one_apply, one_mul, integral_const, probReal_univ, one_smul, mul_one] using
    pair_integral (g := 1) (fun _ => rfl) hi

private theorem pair_weight (h : Observable g) (he : ∀ x, g (-x) = g x) (z : ℝ) :
    MeanWeight volume g (pair z) ∧
      weightedMean volume g (pair z) = ∫ u, g u ∂gaussianReal z 1 := by
  obtain ⟨hi, hi'⟩ := pair_mass z
  obtain ⟨hj, hj'⟩ := pair_integral he (h.kernel (z := z) le_rfl)
  have hp := mul_pos zero_lt_two (mass_pos z)
  refine ⟨⟨hi, hj, hp.trans_eq hi'.symm⟩, ?_⟩
  rw [weightedMean, hi', hj', mul_div_cancel_left₀ _ hp.ne']

theorem Observable.strict (h : Observable g) (he : ∀ x, g (-x) = g x)
    (hm : ∀ x y, x ≠ 0 → |x| < |y| → g x < g y) (hs : |s| < |t|) :
    (∫ u, g u ∂gaussianReal s 1) < ∫ u, g u ∂gaussianReal t 1 := by
  rw [← (pair_weight h he s).2, ← (pair_weight h he t).2]
  apply (pair_weight h he s).1.lt (pair_weight h he t).1
  filter_upwards [Measure.ae_ne volume (0 : ℝ)] with x hx
  filter_upwards [Measure.ae_ne volume (0 : ℝ), Measure.ae_ne volume x, Measure.ae_ne volume (-x)]
    with y hy hy₁ hy₂
  have hn : |y| ≠ |x| := fun h => (not_or.mpr ⟨hy₁, hy₂⟩)
    (sq_eq_sq_iff_eq_or_eq_neg.mp ((sq_eq_sq_iff_abs_eq_abs _ _).mpr h))
  rcases hn.lt_or_gt with h' | h'
  · rw [← neg_mul_neg, neg_sub, neg_sub, mul_comm (pair t x), mul_comm (pair s x)]
    exact mul_pos (sub_pos.mpr (hm _ _ hy h')) (sub_pos.mpr (pair_lt hs h'))
  exact mul_pos (sub_pos.mpr (hm _ _ hx h')) (sub_pos.mpr (pair_lt hs h'))


private theorem gaussian_tail (M : ℝ) :
    Tendsto (fun z => exp (z * M) / mass z) atTop (𝓝 0) := by
  have ht : Tendsto (fun z : ℝ => z * M - z ^ 2 / 2) atTop atBot := by
    refine tendsto_atBot_mono' atTop ?_ tendsto_neg_atTop_atBot
    filter_upwards [eventually_ge_atTop 0, eventually_ge_atTop (2 * (M + 1))] with z hz hu
    linarith only [mul_le_mul_of_nonneg_right hu hz]
  have h := (Real.tendsto_exp_atBot.comp ht).div_const (√(2 * π))
  rw [zero_div] at h
  refine h.congr fun z => ?_
  rw [Function.comp_apply, Real.exp_sub, mass]
  ring

private theorem kernel_integral (s : ℝ) :
    Integrable (LogScale.kernel s) ∧ (∫ x, LogScale.kernel s x) = mass s := by
  have hi := kernel_integrable (z := s) le_rfl (g := 1) measurable_const
    (fun u => by simp [sq_nonneg])
  simpa only [Pi.one_apply, one_mul, integral_const, probReal_univ, one_smul, mul_one] using
    And.intro hi (kernel_integral_eq s 1)

theorem Observable.top (h : Observable g)
    (ht : Tendsto g atTop atTop) :
    Tendsto (fun z => ∫ u, g u ∂gaussianReal z 1) atTop atTop := by
  refine tendsto_atTop.mpr fun b => ?_
  let B := b + 1
  obtain ⟨M, hM⟩ := eventually_atTop.1 (ht.eventually (eventually_ge_atTop B))
  let A := fun z u => B * LogScale.kernel z u - g u * LogScale.kernel z u
  have hi (z) : Integrable (A z) :=
    ((kernel_integral z).1.const_mul B).sub (h.kernel (z := z) le_rfl)
  have hh := (gaussian_tail M).mul_const (∫ u, |A 0 u|)
  rw [zero_mul] at hh
  filter_upwards [eventually_ge_atTop 0, hh.eventually (ge_mem_nhds zero_lt_one)] with z hz hu
  have hle (u : ℝ) : A z u ≤ exp (z * M) * |A 0 u| := by
    by_cases hx : u ≤ M
    · have hk : A z u = exp (z * u) * A 0 u := by
        simp only [A, LogScale.kernel, zero_mul, sub_eq_add_neg, Real.exp_add, Real.exp_zero]
        ring
      rw [hk]
      exact (mul_le_mul_of_nonneg_left (le_abs_self _) (exp_pos _).le).trans
        (mul_le_mul_of_nonneg_right (exp_le_exp.mpr (mul_le_mul_of_nonneg_left hx hz))
          (abs_nonneg _))
    have hg := hM u (le_of_not_ge hx)
    refine le_trans ?_ (by positivity : 0 ≤ exp (z * M) * |A 0 u|)
    exact sub_nonpos.mpr (mul_le_mul_of_nonneg_right hg (exp_pos _).le)
  have hv := integral_mono (hi z) ((hi 0).abs.const_mul _) hle
  have he' : (∫ u, A z u) = mass z * (B - ∫ u, g u ∂gaussianReal z 1) := by
    rw [show (∫ u, A z u) = _ from integral_sub
        ((kernel_integral z).1.const_mul B) (h.kernel (z := z) le_rfl),
      integral_const_mul, (kernel_integral z).2, kernel_integral_eq]
    ring
  rw [he', integral_const_mul] at hv
  rw [div_mul_eq_mul_div, div_le_iff₀ (mass_pos z)] at hu
  rw [← mul_le_mul_iff_right₀ (mass_pos z)]
  unfold B at hv
  linarith only [hu, hv]


theorem Observable.lt_iff (h : Observable g) (he : ∀ x, g (-x) = g x)
    (hm : ∀ x y, x ≠ 0 → |x| < |y| → g x < g y) :
    (∫ u, g u ∂gaussianReal s 1) < (∫ u, g u ∂gaussianReal t 1) ↔ |s| < |t| := by
  refine ⟨fun hl => ?_, h.strict he hm⟩
  refine lt_of_not_ge fun hs => ?_
  rcases hs.eq_or_lt with hs | hs
  · have hp : pair t = pair s := by
      ext u
      rw [pair_eq, pair_eq, ← Real.cosh_abs (t * u), ← Real.cosh_abs (s * u),
        abs_mul, abs_mul, hs]
    rw [← (pair_weight h he s).2, ← (pair_weight h he t).2, hp] at hl
    exact (lt_irrefl _ hl)
  exact hl.not_gt (h.strict he hm hs)

end Rati.SLT.DiscountProbe.Local
