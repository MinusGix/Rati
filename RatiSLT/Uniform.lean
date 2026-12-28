/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Decision
import SLT.VolumeScaling.Comparison

/-!
# Uniform bounds for posterior costs

When the measurement changes with sample size, constants hidden in a
fixed-model rate may depend on the experiment. Here one pair of constants
works at *every* real scale t ≥ 2 and for *every* likelihood between the
same exponential bounds. This includes bounded and oscillating scales.
-/

namespace Rati.SLT

open SingularLearningTheory MeasureTheory Filter Asymptotics Set
open scoped ENNReal

variable {W : Type*} [MeasurableSpace W] {μ : Measure W} {S : Set W}
    {K g F : W → ℝ} {l m l' m' : ℝ}

private theorem uniform_scale_bounds {f : ℝ → ℝ}
    (hm : AntitoneOn f (Ici 2)) (hf : ∀ t, 0 ≤ f t)
    (h : f =Θ[atTop] laplaceScale l m) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ t ≥ (2 : ℝ),
      a * laplaceScale l m t ≤ f t ∧ f t ≤ b * laplaceScale l m t := by
  let r := laplaceScale l m
  have hr {t : ℝ} (ht : 2 ≤ t) : 0 < r t := laplaceScale_pos (by linarith)
  obtain ⟨A, hA, ha⟩ := h.2.exists_pos
  obtain ⟨B, hB, hb⟩ := h.1.exists_pos
  obtain ⟨U, hU⟩ := eventually_atTop.mp (ha.bound.and hb.bound)
  let T := max 2 U
  have hT : 2 ≤ T := le_max_left _ _
  have tail (t : ℝ) (ht : T ≤ t) : A⁻¹ * r t ≤ f t ∧ f t ≤ B * r t := by
    have he := hU t ((le_max_right _ _).trans ht)
    change ‖r t‖ ≤ A * ‖f t‖ ∧ ‖f t‖ ≤ B * ‖r t‖ at he
    simp only [Real.norm_eq_abs, abs_of_nonneg (hf _),
      abs_of_nonneg (hr (hT.trans ht)).le] at he
    exact ⟨(inv_mul_le_iff₀ hA).mpr he.1, he.2⟩
  have hp : 0 < f T := (mul_pos (inv_pos.mpr hA) (hr hT)).trans_le (tail T le_rfl).1
  have hp₂ : 0 < f 2 :=
    hp.trans_le (hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr hT) hT)
  have hpos (x : ℝ) (hx : x ∈ Icc 2 T) : 1 < x := lt_of_lt_of_le (by norm_num) hx.1
  have hne (x : ℝ) (hx : x ∈ Icc 2 T) : x ≠ 0 := (zero_lt_one.trans (hpos x hx)).ne'
  have hc : ContinuousOn r (Icc 2 T) :=
    (continuousOn_id.rpow_const (fun x hx => Or.inl (hne x hx))).mul
      ((continuousOn_id.log hne).rpow_const fun x hx => Or.inl (Real.log_pos (hpos x hx)).ne')
  obtain ⟨s, hs, hmin⟩ := isCompact_Icc.exists_isMinOn (nonempty_Icc.mpr hT) hc
  obtain ⟨u, hu, hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hT) hc
  refine ⟨min A⁻¹ (f T / r u), lt_min (by positivity) (div_pos hp (hr hu.1)),
    max B (f 2 / r s), hB.trans_le (le_max_left _ _), fun t ht => ?_⟩
  rcases le_total T t with ht' | ht'
  · exact ⟨(mul_le_mul_of_nonneg_right (min_le_left _ _) (hr ht).le).trans (tail t ht').1,
      (tail t ht').2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (hr ht).le)⟩
  · have hmem : t ∈ Icc 2 T := ⟨ht, ht'⟩
    constructor
    · calc
        _ ≤ f T / r u * r t := mul_le_mul_of_nonneg_right (min_le_right _ _) (hr ht).le
        _ ≤ f T / r u * r u := mul_le_mul_of_nonneg_left (hmax hmem)
          (div_pos hp (hr hu.1)).le
        _ = f T := div_mul_cancel₀ _ (hr hu.1).ne'
        _ ≤ f t := hm (mem_Ici.mpr ht) (mem_Ici.mpr hT) ht'
    · calc
        f t ≤ f 2 := hm (mem_Ici.mpr le_rfl) (mem_Ici.mpr ht) ht
        _ = f 2 / r s * r s := (div_mul_cancel₀ _ (hr hs.1).ne').symm
        _ ≤ f 2 / r s * r t := mul_le_mul_of_nonneg_left (hmin hmem)
          (div_pos hp₂ (hr hs.1)).le
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (hr ht).le

private theorem integrable_kernel (hS : MeasurableSet S) (hf : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) {t : ℝ} (ht : 0 ≤ t) :
    IntegrableOn (fun w => Real.exp (-(t * K w))) S μ := by
  have : IsFiniteMeasure (μ.restrict S) := ⟨by simpa using hf.lt_top⟩
  refine (integrable_const (μ := μ.restrict S) (1 : ℝ)).mono' (by fun_prop) ?_
  filter_upwards [ae_restrict_mem hS] with w hw
  simp only [Real.norm_eq_abs, Real.abs_exp, Real.exp_le_one_iff, neg_nonpos]
  exact mul_nonneg ht (h₀ w hw)

/-- Extend the asymptotic Laplace estimate down to t = 2 by monotonicity.
The cutoff keeps the logarithm strictly positive. -/
theorem uniform_laplace_bounds (h : HasLLCExponentsOn μ S K l m)
    (hS : MeasurableSet S) (hf : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ t ≥ (2 : ℝ),
      a * laplaceScale l m t ≤ laplaceIntegral μ S K t ∧
      laplaceIntegral μ S K t ≤ b * laplaceScale l m t := by
  refine uniform_scale_bounds ?_ (fun _ => integral_nonneg fun _ => (Real.exp_pos _).le)
    (h.laplace_isTheta hK.aemeasurable ((ae_restrict_mem hS).mono h₀) hf)
  intro u hu v hv huv
  have hu₀ : 0 ≤ u := le_trans (by norm_num : (0:ℝ) ≤ 2) hu
  exact setIntegral_mono_on (integrable_kernel hS hf hK h₀ (hu₀.trans huv))
    (integrable_kernel hS hf hK h₀ hu₀) hS fun w hw =>
      Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_right huv (h₀ w hw)))

/-- Exponential bounds on a likelihood. The total information scale t may
have no fixed relation to the number of observations. -/
def LikelihoodBounds (S : Set W) (K F : W → ℝ) (c C D t : ℝ) : Prop :=
  ∀ w ∈ S, Real.exp (-D - t * (C * K w)) ≤ F w ∧ F w ≤ Real.exp (D - t * (c * K w))

/-- The same constants work even when the two additive errors depend on
the sample. Retaining this dependence is useful for moments of log evidence. -/
theorem uniform_integral_bounds_explicit (h : HasLLCExponentsOn μ S K l m)
    (hS : MeasurableSet S) (hf : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ D E : ℝ, ∀ t ≥ (2 : ℝ), ∀ F : W → ℝ, Measurable F →
      (∀ w ∈ S, Real.exp (-D - t * (C * K w)) ≤ F w ∧ F w ≤ Real.exp (E - t * (c * K w))) →
      Real.exp (-D) * a * laplaceScale l m t ≤ (∫ w in S, F w ∂μ) ∧
      (∫ w in S, F w ∂μ) ≤ Real.exp E * b * laplaceScale l m t := by
  have bounds (k : ℝ) (hk : 0 < k) :=
    uniform_laplace_bounds
      (h.mul_unit (u := fun _ => k) h₀ hk hk (fun _ _ => ⟨le_rfl, le_rfl⟩))
      hS hf (measurable_const.mul hK) (fun w hw => mul_nonneg hk.le (h₀ w hw))
  obtain ⟨a, ha, _, _, hlow⟩ := bounds C hC
  obtain ⟨_, _, b, hb, hupp⟩ := bounds c hc
  refine ⟨a, ha, b, hb, fun D E t ht F hF hbnd => ?_⟩
  have hi (k : ℝ) (hk : 0 < k) := integrable_kernel hS hf
    (measurable_const.mul hK) (fun w hw => mul_nonneg hk.le (h₀ w hw))
    (by linarith : 0 ≤ t)
  simp only [sub_eq_add_neg, Real.exp_add] at hbnd
  have hiF : IntegrableOn F S μ := by
    refine ((hi c hc).const_mul (Real.exp E)).mono' hF.aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem hS] with w hw
    have hpos : 0 < F w := (mul_pos (Real.exp_pos _) (Real.exp_pos _)).trans_le (hbnd w hw).1
    rw [Real.norm_eq_abs, abs_of_pos hpos]
    exact (hbnd w hw).2
  have hl := setIntegral_mono_on ((hi C hC).const_mul (Real.exp (-D))) hiF hS
    (fun w hw => (hbnd w hw).1)
  have hu := setIntegral_mono_on hiF ((hi c hc).const_mul (Real.exp E)) hS
    (fun w hw => (hbnd w hw).2)
  rw [integral_const_mul] at hl hu
  rw [mul_assoc, mul_assoc]
  exact ⟨(mul_le_mul_of_nonneg_left (hlow t ht).1 (Real.exp_pos _).le).trans hl,
    hu.trans (mul_le_mul_of_nonneg_left (hupp t ht).2 (Real.exp_pos _).le)⟩

/-- Uniform evidence bounds. The constants work for all likelihoods that
satisfy the same comparison with a reference loss K. -/
theorem uniform_integral_bounds (h : HasLLCExponentsOn μ S K l m)
    (hS : MeasurableSet S) (hf : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (D : ℝ) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ t ≥ (2 : ℝ), ∀ F : W → ℝ, Measurable F →
      LikelihoodBounds S K F c C D t →
      a * laplaceScale l m t ≤ (∫ w in S, F w ∂μ) ∧
      (∫ w in S, F w ∂μ) ≤ b * laplaceScale l m t := by
  obtain ⟨a, ha, b, hb, he⟩ := uniform_integral_bounds_explicit h hS hf hK h₀ hc hC
  exact ⟨Real.exp (-D) * a, by positivity, Real.exp D * b, by positivity, he D D⟩

/-- The decision rate with explicit quantifier order. The constants are
independent of t, the data, and the design, provided that the exponential
bounds use the given c, C and D. -/
theorem uniform_posteriorMean_bounds (h : HasLLCExponentsOn μ S K l m)
    (h' : HasLLCExponentsOn (weightedPrior μ g) S K l' m')
    (hS : MeasurableSet S) (hg : Measurable g) (hg₀ : ∀ w ∈ S, 0 ≤ g w)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hf : μ S ≠ ⊤)
    (hf' : weightedPrior μ g S ≠ ⊤) {c C : ℝ} (hc : 0 < c) (hC : 0 < C) (D : ℝ) :
    ∃ a > (0 : ℝ), ∃ b > (0 : ℝ), ∀ t ≥ (2 : ℝ), ∀ F : W → ℝ, Measurable F →
      LikelihoodBounds S K F c C D t →
      let r := t ^ (l - l') * Real.log t ^ (m' - m)
      a * r ≤ posteriorMean μ S g F ∧ posteriorMean μ S g F ≤ b * r := by
  obtain ⟨a, ha, b, hb, hden⟩ := uniform_integral_bounds h hS hf hK h₀ hc hC D
  obtain ⟨u, hu, v, hv, hnum⟩ := uniform_integral_bounds h' hS hf' hK h₀ hc hC D
  refine ⟨u / b, by positivity, v / a, by positivity, fun t ht F hF he => ?_⟩
  have ht₁ : 1 < t := by linarith
  have hs : t ^ (l - l') * Real.log t ^ (m' - m) =
      laplaceScale l' m' t / laplaceScale l m t := by
    unfold laplaceScale
    rw [mul_div_mul_comm, ← Real.rpow_sub (by linarith : 0 < t), ← Real.rpow_sub (Real.log_pos ht₁)]
    ring_nf
  obtain ⟨hd₁, hd₂⟩ := hden t ht F hF he
  obtain ⟨hn₁, hn₂⟩ := hnum t ht F hF he
  have hp := laplaceScale_pos (lam := l) (theta := m) ht₁
  have hq := laplaceScale_pos (lam := l') (theta := m') ht₁
  dsimp only
  rw [posteriorMean_eq_ratio hS hg hg₀, hs, div_mul_div_comm, div_mul_div_comm]
  exact ⟨div_le_div₀ ((mul_pos hu hq).le.trans hn₁) hn₁ ((mul_pos ha hp).trans_le hd₁) hd₂,
    div_le_div₀ (mul_pos hv hq).le hn₂ (mul_pos ha hp) hd₁⟩

end Rati.SLT
