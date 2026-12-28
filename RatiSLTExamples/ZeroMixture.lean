/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.ZeroSlices

/-!
# A necessary and sufficient condition at the unsupported zero reward

At true zero, the actions are fair regardless of the exponent. With
an independent uniform reward prior, the posterior second moment is
of order E[w³] / E[w] in probability, averaging over the learner's
speed prior. This covers arbitrary distributions on nonnegative speeds.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.UnknownSpeed

open Filter MeasureTheory Set
open scoped Topology ENNReal

variable {μ : Measure ℝ} [IsProbabilityMeasure μ] {M : ℝ}

/-- Deployment cost in the unknown-speed model with uniform reward prior. -/
def squareCost (μ : Measure ℝ) [IsProbabilityMeasure μ] := fullCost μ uniformReward (fun x => x ^ 2)

theorem zero_comparison (ha : ∀ᵐ α ∂μ, 0 ≤ α) (hm : 0 ≤ M) :
    ∃ l > (0 : ℝ), ∃ u > (0 : ℝ), ∀ n, 1 ≤ n → ∀ a : Fin n → Bool, typical a M →
      l * zeroRate μ n ≤ squareCost μ n a ∧ squareCost μ n a ≤ u * zeroRate μ n := by
  have hc := curvature_pos
  obtain ⟨h₁, h₃⟩ := ShiftedQuadratic.slices (show 0 < curvature / 2 by positivity)
    (show 0 < 1 / 2 + curvature / 2 by positivity) (M / (2 * curvature) + 8 * curvature)
  obtain ⟨l, hl, u, hu, h⟩ := mixture_comparison μ ha hm (by fun_prop) (fun _ _ => by norm_num) h₁
  obtain ⟨p, hp, q, hq, h'⟩ := mixture_comparison μ ha hm (by fun_prop) square_le h₃
  refine ⟨p / u, by positivity, q / l, by positivity, fun n hn a ht => ?_⟩
  have he := h n hn a ht
  have hg := h' n hn a ht
  have hv := moment_pos μ hn 1
  have hw := moment_pos μ hn 3
  have hz := (mul_pos hl hv).trans_le he.1
  have hy := (mul_pos hp hw).trans_le hg.1
  rw [squareCost, cost_ratio, zeroRate, div_mul_div_comm, div_mul_div_comm]
  exact ⟨(div_le_div_of_nonneg_left (mul_pos hp hw).le hz he.2).trans
      (div_le_div_of_nonneg_right hg.1 hz.le),
    (div_le_div_of_nonneg_left hy.le (mul_pos hl hv) he.1).trans
      (div_le_div_of_nonneg_right hg.2 (mul_pos hl hv).le)⟩

theorem zeroRate_le_of_upper {b : ℝ} (hb : ∀ᵐ α ∂μ, α ≤ b) {n : ℕ} (hn : 1 ≤ n) :
    zeroRate μ n ≤ width n b ^ 2 := by
  rw [zeroRate, div_le_iff₀ (moment_pos μ hn 1)]
  unfold moment
  rw [← integral_const_mul]
  refine integral_mono_ae (width_integrable μ hn 3)
    ((width_integrable μ hn 1).const_mul _) ?_
  filter_upwards [hb] with α hα
  have he : width n α ≤ width n b := by
    exact Real.rpow_le_rpow_of_exponent_le (by exact_mod_cast hn : (1 : ℝ) ≤ n)
      (neg_le_neg (max_le_max (sub_le_sub_left hα _) le_rfl))
  rw [show (3 : ℕ) = 2 + 1 by decide, pow_add]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (width_pos hn _).le he 2)
    (pow_pos (width_pos hn _) _).le

theorem width_zero {b : ℝ} (hb : b < 1 / 2) :
    Tendsto (fun n => width n b) atTop (𝓝 0) := by
  simp_rw [width, max_eq_left (sub_nonneg.mpr hb.le)]
  exact (tendsto_rpow_neg_atTop (sub_pos.mpr hb)).comp tendsto_natCast_atTop_atTop

theorem zeroRate_zero {b : ℝ} (h : ∀ᵐ α ∂μ, α ≤ b) (hb : b < 1 / 2) :
    Tendsto (zeroRate μ) atTop (𝓝 0) := by
  have ht := (width_zero hb).pow 2
  rw [zero_pow (by decide : 2 ≠ 0)] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht ?_ ?_
  · filter_upwards [eventually_ge_atTop 1] with n hn using (zeroRate_pos μ hn).le
  · filter_upwards [eventually_ge_atTop 1] with n hn using zeroRate_le_of_upper h hn

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {X : ∀ n, Fin n → Ω → Bool}

/-- Each row consists of independent fair signs. Rows can be arbitrarily
dependent. The unit design in this hypothesis specifies the fair law. -/
theorem zero_rate (ha : ∀ᵐ α ∂μ, 0 ≤ α)
    (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) :
    HasRateInProbability P (fun n ω => squareCost μ n (fun i => X n i ω)) (zeroRate μ) := by
  intro ε hε
  obtain ⟨l, hl, u, hu, h⟩ := zero_comparison ha (inv_pos.mpr hε).le
  refine ⟨l, hl, u, hu, ?_⟩
  filter_upwards [eventually_ge_atTop 1] with n hn
  refine (measure_mono ?_).trans ((hX n).score_bound hε)
  intro ω hω ht
  apply hω
  refine h n hn _ ?_
  simpa [strength, typical] using ht

theorem zero_consistent_iff (ha : ∀ᵐ α ∂μ, 0 ≤ α)
    (hX : ∀ n, IsProbeSample P (fun _ => 1) 0 (X n)) :
    TendstoInMeasure P (fun n ω => squareCost μ n (fun i => X n i ω)) atTop (fun _ => 0) ↔
      Tendsto (zeroRate μ) atTop (𝓝 0) :=
  (zero_rate ha hX).tendstoInMeasure_zero_iff
    ((eventually_ge_atTop 1).mono fun _ hn => (zeroRate_pos μ hn).le)

end Rati.SLT.DiscountProbe.UnknownSpeed
