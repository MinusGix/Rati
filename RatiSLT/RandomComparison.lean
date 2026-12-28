/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Empirical
import Rati.Learning.Measure

/-!
# A criterion for matching typical and mean rates

Use one nonnegative random multiplier to compare a statistic to its
deterministic scale in both directions. Controlling the mean of that
multiplier suffices. The multiplier can depend on the same record.
-/

noncomputable section
namespace Rati.SLT

open Rati.Learning Filter MeasureTheory

variable {α : Type*} [Fintype α] {p : ProbDist α ℝ}
  {r l b M : ℝ} {Y F : α → ℝ}

/-- A two-sided comparison with an integrable random factor. -/
structure RandomComparison (p : ProbDist α ℝ) (Y F : α → ℝ) (r l b M : ℝ) : Prop where
  nonneg : ∀ x, 0 ≤ Y x
  factor_nonneg : ∀ x, 0 ≤ F x
  lower : ∀ x, l * r ≤ F x * Y x
  upper : ∀ x, Y x ≤ b * r * F x
  mean_le : p.expect F ≤ M

theorem RandomComparison.mean (h : RandomComparison p Y F r l b M)
    (hl : 0 < l) (hb : 0 < b) (hr : 0 ≤ r) (hM : 0 < M) :
    l / (4 * M) * r ≤ p.expect Y ∧ p.expect Y ≤ b * M * r := by
  constructor
  · have h₁ (x) : l * r ≤ 2 * M * Y x + (l * r / (2 * M)) * F x := by
      rcases le_total (F x) (2 * M) with hx | hx
      · exact le_add_of_le_of_nonneg ((h.lower x).trans
          (mul_le_mul_of_nonneg_right hx (h.nonneg x)))
          (mul_nonneg (by positivity) (h.factor_nonneg _))
      · refine le_add_of_nonneg_of_le (mul_nonneg (by positivity) (h.nonneg x)) ?_
        exact (div_mul_cancel₀ (l * r) (by positivity : 2 * M ≠ 0)).symm.le.trans
          (mul_le_mul_of_nonneg_left hx (by positivity))
    have he := p.expect_mono h₁
    rw [ProbDist.expect_const, ProbDist.expect_add, ProbDist.expect_const_mul,
      ProbDist.expect_const_mul] at he
    have h₂ := mul_le_mul_of_nonneg_left h.mean_le
      (show 0 ≤ l * r / (2 * M) by positivity)
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have h₃ : l * r / (2 * M) * M = l * r / 2 := by field_simp
    linarith only [he, h₂, h₃]
  · have he := p.expect_mono h.upper
    rw [ProbDist.expect_const_mul] at he
    exact he.trans ((mul_le_mul_of_nonneg_left h.mean_le (by positivity)).trans_eq (by ring))

theorem RandomComparison.on_event (h : RandomComparison p Y F r l b M)
    (hb : 0 < b) (hr : 0 ≤ r) {K : ℝ} (hK : 0 < K) {x : α} (hx : F x ≤ K) :
    l / K * r ≤ Y x ∧ Y x ≤ b * K * r := by
  constructor
  · rw [div_mul_eq_mul_div, div_le_iff₀' hK]
    exact (h.lower x).trans (mul_le_mul_of_nonneg_right hx (h.nonneg x))
  · exact (h.upper x).trans
      ((mul_le_mul_of_nonneg_left hx (by positivity)).trans_eq (by ring))

theorem HasRateInProbability.of_randomComparison {Ω : Type*} [MeasurableSpace Ω]
    {P : Measure Ω} [IsProbabilityMeasure P]
    {I : ℕ → Type*} [∀ n, Fintype (I n)]
    [∀ n, MeasurableSpace (I n)] [∀ n, MeasurableSingletonClass (I n)]
    {X : ∀ n, Ω → I n} {q : ∀ n, ProbDist (I n) ℝ}
    {Y F : ∀ n, I n → ℝ} {s : ℕ → ℝ}
    (hX : ∀ n, MeasurePreserving (X n) P (q n).toPMF.toMeasure)
    (hl : 0 < l) (hb : 0 < b) (hM : 0 < M) (hs : ∀ n, 0 ≤ s n)
    (hc : ∀ n, RandomComparison (q n) (Y n) (F n) (s n) l b M) :
    HasRateInProbability P (fun n ω => Y n (X n ω)) s := by
  intro ε hε
  let K := M / ε
  have hp : 0 < K := div_pos hM hε
  refine ⟨l / K, by positivity, b * K, by positivity, Eventually.of_forall fun n => ?_⟩
  let G ω := F n (X n ω)
  have hi : Integrable G P :=
    (hX n).integrable_comp_of_integrable (g := F n) Integrable.of_finite
  have he : (∫ ω, G ω ∂P) ≤ M := by
    unfold G
    rw [← integral_map (hX n).measurable.aemeasurable
      (measurable_of_finite (F n)).aestronglyMeasurable, (hX n).map_eq, ProbDist.integral_toPMF]
    exact (hc n).mean_le
  rw [ENNReal.le_ofReal_iff_toReal_le (measure_ne_top _ _) hε.le]
  refine (measureReal_mono (s₂ := {ω | K ≤ G ω}) ?_).trans ?_
  · exact fun ω hw => le_of_not_ge (fun hx =>
      hw ((hc n).on_event hb (hs n) hp (x := X n ω) hx))
  have ht := mul_meas_ge_le_integral_of_nonneg
    (Filter.Eventually.of_forall fun ω => (hc n).factor_nonneg (X n ω)) hi K
  apply (mul_le_mul_iff_right₀ hp).mp
  exact (ht.trans he).trans_eq (div_mul_cancel₀ _ hε.ne').symm

end Rati.SLT
