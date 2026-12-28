/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.EvidenceComparison
import RatiSLT.Decision

/-!
# A fourth-moment criterion for posterior means

An expected log estimate alone need not control rare records. Instead
reflect the denominator, use the fourth moment of the target in the
numerator, and apply the same projection to both. This bounds the
arithmetic mean from a deterministic pair of integral comparisons.
-/

noncomputable section
namespace Rati.SLT

open Rati.Learning MeasureTheory Set Filter

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {g F : W → ℝ}

/-- A supporting line gives Jensen's inequality for a posterior
without constructing a new probability measure for each record. -/
theorem posterior_supporting_line {φ : ℝ → ℝ} (hF : 0 ≤ F) (hi : Integrable F μ)
    (hg : Integrable (fun w => g w * F w) μ)
    (hh : Integrable (fun w => φ (g w) * F w) μ) (hn : 0 ≤ φ)
    (ht : ∀ y, ∃ a, ∀ x, a * x + (φ y - a * y) ≤ φ x) :
    φ (posteriorMean μ univ g F) * (∫ w, F w ∂μ) ≤ ∫ w, φ (g w) * F w ∂μ := by
  let y := posteriorMean μ univ g F
  rcases (integral_nonneg (μ := μ) hF).eq_or_lt with h₀ | hp
  · rw [← h₀, mul_zero]
    exact integral_nonneg fun w => mul_nonneg (hn _) (hF w)
  have he : (∫ w, g w * F w ∂μ) = y * ∫ w, F w ∂μ := by
    unfold y
    rw [posteriorMean, setIntegral_univ, setIntegral_univ, div_mul_cancel₀ _ hp.ne']
  obtain ⟨a, ha⟩ := ht y
  have h := integral_mono ((hg.const_mul a).add (hi.const_mul (φ y - a * y))) hh
    (fun w => show a * (g w * F w) + (φ y - a * y) * F w ≤ φ (g w) * F w from by
      rw [← mul_assoc, ← add_mul]
      exact mul_le_mul_of_nonneg_right (ha _) (hF w))
  simp only [Pi.add_apply] at h
  rw [integral_add (hg.const_mul _) (hi.const_mul _), integral_const_mul,
    integral_const_mul, he] at h
  change φ y * _ ≤ _
  linarith only [h]

theorem posterior_square_le (hF : 0 ≤ F) (hi : Integrable F μ)
    (hg : Integrable (fun w => g w * F w) μ) (hh : Integrable (fun w => g w ^ 2 * F w) μ) :
    posteriorMean μ univ g F ^ 2 ≤ posteriorMean μ univ (fun w => g w ^ 2) F := by
  rcases (integral_nonneg (μ := μ) hF).eq_or_lt with h₀ | hp
  · simp [posteriorMean, ← h₀]
  have ht := posterior_supporting_line (φ := fun t => t ^ 2) hF hi hg hh
    (fun _ => sq_nonneg _) (fun y => ⟨2*y, fun x => by linarith only [sq_nonneg (x-y)]⟩)
  simpa only [posteriorMean, setIntegral_univ] using (le_div_iff₀ hp).mpr ht

theorem posterior_fourth_le (hF : 0 ≤ F) (hi : Integrable F μ)
    (hg : Integrable (fun w => g w * F w) μ) (hh : Integrable (fun w => g w ^ 4 * F w) μ) :
    posteriorMean μ univ g F ^ 4 * (∫ w, F w ∂μ) ≤ ∫ w, g w ^ 4 * F w ∂μ := by
  refine posterior_supporting_line (φ := fun t => t ^ 4) hF hi hg hh (fun _ => by positivity)
    (fun y => ⟨4*y^3, fun x => ?_⟩)
  linarith only [sq_nonneg (x ^ 2 - y ^ 2), sq_nonneg (y * (x - y))]

namespace BinaryEvidence

open BinaryRegression DiscountProbe

variable {n : ℕ} {d : Fin n → ℝ} {t : ℝ} {v : W → ℕ → ℝ}

theorem screen_inv_mean (ht : 0 < t) (hd : strength d ≤ t) :
    (reference n).expect (fun a => (screen d t a)⁻¹) ≤ Real.sqrt 2 := by
  simp only [reference_eq_zero, screen, Real.exp_neg, inv_inv]
  exact projection_exp_square 0 d ht hd

private theorem comparison {y z x u L s : ℝ} (hu : 0 ≤ u) (hx : 0 ≤ x)
    (hL : 0 ≤ L) (hs : 0 < s) (hl : L ^ 2 ≤ z * x) (hy : y ^ 4 * z ≤ u) :
    4 * L * y ≤ u * s + x * s + (2 * L) * s⁻¹ := by
  have h : (y ^ 2 * L) ^ 2 ≤ u * x := by
    rw [mul_pow, ← pow_mul, show 2 * 2 = 4 from rfl]
    refine (mul_le_mul_of_nonneg_left hl (by positivity : 0 ≤ y ^ 4)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right hy hx
  have he : 2 * y ^ 2 * L ≤ u + x := by linarith only [pair_lower (t := 1) hu hx h]
  have hs' : 2 * y ≤ y ^ 2 * s + s⁻¹ := by
    rw [← mul_le_mul_iff_left₀ hs, add_mul, inv_mul_cancel₀ hs.ne']
    linarith only [sq_nonneg (y * s - 1)]
  linarith only [mul_le_mul_of_nonneg_right he hs.le, mul_le_mul_of_nonneg_right hs' hL]

variable [IsFiniteMeasure μ]

def report (μ : Measure W) (v : W → ℕ → ℝ) (g : W → ℝ) (n : ℕ) (a : Row n) :=
  posteriorMean μ univ g (fun w => model v n w a)

theorem report_bound (hv : Measurable v) (hg : Integrable g μ)
    (hg₄ : Integrable (fun w => g w ^ 4) μ) (ht : 0 < t) (hd : strength d ≤ t)
    {J : W → ℝ} (hj : Integrable J μ)
    (h : ∀ᵐ w ∂μ, g w ^ 4 * Real.exp (-separation v d t w) ≤ J w) :
    let L := mass μ (energy v n)
    4 * L * (reference n).expect (report μ v g n) ≤
      (∫ w, J w ∂μ) * Real.sqrt 2 + mass μ (separation v d t) * Real.sqrt 2 +
        2 * L * Real.sqrt 2 := by
  intro L
  let g₄ (w : W) := g w ^ 4
  have hL : 0 ≤ L := integral_nonneg fun _ => (Real.exp_pos _).le
  have h₁ := weighted_upper hv hg₄ (fun w => by positivity) ht hd hj h
  have h₂ := marginal_upper hv.neg μ ht hd
  rw [separation_neg] at h₂
  have h₃ := mul_le_mul_of_nonneg_left (screen_inv_mean ht hd)
    (by positivity : 0 ≤ 2 * L)
  refine le_trans ?_ (add_le_add (add_le_add h₁ h₂) h₃)
  rw [← ProbDist.expect_const_mul, ← ProbDist.expect_add, ← ProbDist.expect_const_mul,
    ← ProbDist.expect_add]
  refine (reference n).expect_mono fun a => ?_
  have hi : Integrable (fun w => model v n w a) μ := by
    simpa only [one_mul] using weighted_integrable hv (integrable_const (μ := μ) (1 : ℝ)) n a
  have hu : 0 ≤ relative (weight μ v g₄) n a :=
    mul_nonneg (by positivity) (integral_nonneg fun w => mul_nonneg
      (by unfold g₄; positivity) ((model _ _ _).nonneg _))
  refine comparison hu (marginal_nonneg hv.neg μ n a) hL (Real.exp_pos _)
    (mass_sq_le hv μ n a) ?_
  have he := posterior_fourth_le (F := fun w => model v n w a)
    (fun _ => (model _ _ _).nonneg _) hi (weighted_integrable hv hg n a)
    (weighted_integrable hv hg₄ n a)
  simp only [marginal, relative, weight, Pi.one_apply, one_mul]
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left he (by positivity)

/-- One majorant controls both the ordinary and the fourth-moment
integrals. Its integral is compared to the energy integral. -/
theorem report_mean (hv : Measurable v) (ht : 0 < t) (hd : strength d ≤ t)
    (hl : 0 < mass μ (energy v n)) {C B : ℝ} {J : W → ℝ} (hj : Integrable J μ)
    (hc : (∫ w, J w ∂μ) ≤ C * mass μ (energy v n))
    (hg : Measurable g) (hb : ∀ᵐ w ∂μ, |g w| ≤ B)
    (h : ∀ᵐ w ∂μ, Real.exp (-separation v d t w) ≤ J w ∧
      g w ^ 4 * Real.exp (-separation v d t w) ≤ J w) :
    (reference n).expect (report μ v g n) ≤ (C + 1) * Real.sqrt 2 / 2 := by
  have hi : Integrable g μ :=
    (integrable_const B).mono' hg.aestronglyMeasurable (by simpa only [Real.norm_eq_abs])
  have hi' : Integrable (fun w => g w ^ 4) μ := by
    refine (integrable_const (B ^ 4)).mono' (by fun_prop) ?_
    filter_upwards [hb] with w hw
    rw [Real.norm_eq_abs, abs_pow]
    exact pow_le_pow_left₀ (abs_nonneg _) hw _
  have he := report_bound hv hi hi' ht hd hj (h.mono fun _ hw => hw.2)
  have hu : mass μ (separation v d t) ≤ C * mass μ (energy v n) :=
    (integral_mono_ae (mass_integrable (separation_measurable hv d t)
      (fun _ => by unfold separation; positivity)) hj (h.mono fun _ hw => hw.1)).trans hc
  apply (mul_le_mul_iff_right₀ (by positivity : 0 < 4 * mass μ (energy v n))).mp
  refine he.trans ?_
  linarith only [mul_le_mul_of_nonneg_right hc (Real.sqrt_nonneg 2),
    mul_le_mul_of_nonneg_right hu (Real.sqrt_nonneg 2)]

end BinaryEvidence
end Rati.SLT
