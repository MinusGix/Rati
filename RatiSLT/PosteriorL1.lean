/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorDomination

/-! # Uniform posterior stability under integrated likelihood error

The two likelihoods may cross and may both change with the sample
size. The reference mass needs a positive lower bound. No lower
bound on either pointwise likelihood is required.
-/

noncomputable section
namespace Rati.SLT
open MeasureTheory Set Filter
open scoped Topology

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
  {g F G : W → ℝ} {a b : ℝ}

theorem integral_error_abs (hi : Integrable F μ) (hj : Integrable G μ) :
    |(∫ x, F x ∂μ) - ∫ x, G x ∂μ| ≤ ∫ x, |F x - G x| ∂μ := by
  rw [← integral_sub hi hj]
  exact abs_integral_le_integral_abs

theorem integral_payoff_error (hi : Integrable F μ) (hj : Integrable G μ)
    (hg : AEStronglyMeasurable g μ) (hb : ∀ᵐ x ∂μ, |g x| ≤ 1) :
    |(∫ x, g x * F x ∂μ) - ∫ x, g x * G x ∂μ| ≤ ∫ x, |F x - G x| ∂μ := by
  have hh : ∀ᵐ x ∂μ, ‖g x‖ ≤ 1 := by simpa only [Real.norm_eq_abs] using hb
  have hu := hi.bdd_mul hg hh
  have hv := hj.bdd_mul hg hh
  refine (integral_error_abs hu hv).trans (integral_mono_ae (hu.sub hv).abs (hi.sub hj).abs ?_)
  filter_upwards [hb] with x hx
  rw [← mul_sub, abs_mul]
  exact mul_le_of_le_one_left (abs_nonneg _) hx

private theorem fraction_error {s t u v r : ℝ} (hs : 0 < s) (ht : 0 < t)
    (hv : |v| ≤ t) (hd : |s - t| ≤ r) (he : |u - v| ≤ r) :
    |u / s - v / t| ≤ 2 * r / s := by
  have hb : |v / t| ≤ 1 := by rw [abs_div, abs_of_pos ht, div_le_one ht]; exact hv
  rw [le_div_iff₀ hs, ← abs_of_pos hs, ← abs_mul, abs_of_pos hs, sub_mul, div_mul_cancel₀ _ hs.ne']
  have hh : u - v / t * s = (u - v) - v / t * (s - t) := by
    rw [mul_sub, div_mul_cancel₀ _ ht.ne']
    ring
  rw [hh]
  refine (abs_sub _ _).trans ?_
  rw [abs_mul, two_mul]
  exact add_le_add he ((mul_le_of_le_one_left (abs_nonneg _) hb).trans hd)

theorem posteriorMean_error (hi : IntegrableOn F S μ) (hj : IntegrableOn G S μ)
    (hn : 0 ≤ᵐ[μ.restrict S] G)
    (hs : 0 < ∫ x in S, F x ∂μ) (ht : 0 < ∫ x in S, G x ∂μ)
    (hg : AEStronglyMeasurable g (μ.restrict S)) (hb : ∀ᵐ x ∂μ.restrict S, |g x| ≤ 1) :
    |posteriorMean μ S g F - posteriorMean μ S g G| ≤
      2 * (∫ x in S, |F x - G x| ∂μ) / ∫ x in S, F x ∂μ := by
  refine fraction_error hs ht ?_ (integral_error_abs hi hj) (integral_payoff_error hi hj hg hb)
  have hh := (integral_payoff_bounds hj hn hg
    (hb.mono fun _ hh => (abs_le.mp hh : _ ∈ Icc (-1 : ℝ) 1))).2
  simpa only [neg_one_mul, one_mul, mem_Icc, abs_le] using hh

variable {U V : ℕ → W → ℝ}

theorem posteriorMean_uniform (hi : ∀ᶠ n in atTop, IntegrableOn (U n) S μ)
    (hj : ∀ᶠ n in atTop, IntegrableOn (V n) S μ)
    (hn : ∀ᶠ n in atTop, 0 ≤ᵐ[μ.restrict S] V n)
    (ha : 0 < a) (ht : ∀ᶠ n in atTop, a ≤ ∫ x in S, V n x ∂μ)
    (he : Tendsto (fun n => ∫ x in S, |U n x - V n x| ∂μ) atTop (𝓝 0)) :
    ∀ ε > (0 : ℝ), ∀ᶠ n in atTop, ∀ g : W → ℝ,
      AEStronglyMeasurable g (μ.restrict S) → (∀ᵐ x ∂μ.restrict S, |g x| ≤ 1) →
      |posteriorMean μ S g (U n) - posteriorMean μ S g (V n)| < ε := by
  intro ε hε
  have hu := (he.const_mul 2).div_const (a / 2)
  rw [mul_zero, zero_div] at hu
  filter_upwards [hi, hj, hn, ht, he.eventually (gt_mem_nhds (half_pos ha)),
    hu.eventually (gt_mem_nhds hε)] with n hf hk hb hh hl hr g hg hbg
  have hd : a / 2 ≤ ∫ x in S, U n x ∂μ := by
    linarith only [(abs_le.mp (integral_error_abs hf hk)).1, hh, hl]
  refine ((posteriorMean_error hf hk hb ((half_pos ha).trans_le hd) (ha.trans_le hh) hg hbg).trans
    (div_le_div_of_nonneg_left ?_ (half_pos ha) hd)).trans_lt hr
  exact mul_nonneg zero_le_two (integral_nonneg fun _ => abs_nonneg _)

/-- A moving comparison density need not have a limit of its own. -/
theorem integrated_error_zero {B : W → ℝ}
    (hi : ∀ᶠ n in atTop, AEStronglyMeasurable (U n) μ)
    (hj : ∀ᶠ n in atTop, AEStronglyMeasurable (V n) μ)
    (hd : Integrable B μ)
    (hf : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, |U n x| ≤ B x)
    (hg : ∀ᶠ n in atTop, ∀ᵐ x ∂μ, |V n x| ≤ B x)
    (he : ∀ᵐ x ∂μ, Tendsto (fun n => U n x - V n x) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ x, |U n x - V n x| ∂μ) atTop (𝓝 0) := by
  have ht := tendsto_integral_filter_of_dominated_convergence
    (F := fun n x => |U n x - V n x|) (f := fun _ => 0)
    (fun x => B x + B x) (by
      filter_upwards [hi, hj] with n hu hv using (hu.sub hv).norm)
    (by
      filter_upwards [hf, hg] with n hu hv
      filter_upwards [hu, hv] with x hx hy
      rw [Real.norm_eq_abs, abs_abs]
      exact (abs_sub _ _).trans (add_le_add hx hy))
    (hd.add hd) (by
      filter_upwards [he] with x hx
      simpa only [abs_zero] using hx.abs)
  rwa [integral_zero] at ht

end Rati.SLT
