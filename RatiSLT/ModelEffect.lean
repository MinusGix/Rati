/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.Empirical

/-! # A relative effect of adding a latent reward model

The same pair of linear inequalities bounds both posterior costs
on individual records and their means. Passing to a relative change
only after taking the means gives a different comparison scale.
-/

noncomputable section
namespace Rati.SLT.ModelEffect
open MeasureTheory Filter Asymptotics
open scoped ENNReal Topology

variable {y x s ρ U z : ℝ}

/-- Y, X are the costs without and with the latent model. S is the
posterior mass of the direct model before adding the latent model.
U bounds the latent Bayes factor against the baseline mixture,
which is S times the latent-to-direct Bayes factor. -/
structure Bounds (y x s ρ U : ℝ) : Prop where
  base : 0 < y
  full : 0 < x
  mass : 0 < s
  odds : 0 ≤ ρ
  factor : 0 ≤ U
  lower : y + ρ / 2 * (s - y) ≤ (1 + ρ * U) * x
  upper : x ≤ y + ρ / 2 * s

/-- Fraction of the new cost accounted for by the increase. -/
def change (y x : ℝ) := 1 - y / x

/-- Transition between the two regimes, expressed in direct cost
per unit of direct posterior mass. -/
def fraction (ρ z : ℝ) := ρ / (2 * z + ρ)

theorem fraction_mem (hρ : 0 ≤ ρ) (hz : 0 < z) : fraction ρ z ∈ Set.Icc (0 : ℝ) 1 :=
  ⟨div_nonneg hρ (by positivity), (div_le_one (by positivity)).mpr (by linarith)⟩

theorem fraction_compl (hρ : 0 ≤ ρ) (hz : 0 < z) :
    1 - fraction ρ z = 2 * z / (2 * z + ρ) := by
  unfold fraction
  field_simp
  ring

theorem fraction_ratio (hρ : 0 ≤ ρ) (hy : 0 < y) (hs : 0 < s) :
    fraction ρ (y / s) = ρ * s / (2 * y + ρ * s) := by
  unfold fraction
  field_simp

theorem Bounds.le (h : Bounds y x s ρ U) : change y x ≤ fraction ρ (y / s) := by
  have hρ := h.odds
  have hs := h.mass
  have hy := h.base
  rw [change, fraction_ratio hρ hy hs]
  refine (sub_le_sub le_rfl (div_le_div_of_nonneg_left hy.le h.full h.upper)).trans_eq ?_
  field_simp
  ring

/-- The relative error of the transition curve is bounded uniformly
in the odds, including at zero odds. -/
theorem Bounds.ge (h : Bounds y x s ρ U) (he : (1 + 2 * U) * (y / s) ≤ 1) :
    (1 - (1 + 2 * U) * (y / s)) * fraction ρ (y / s) ≤ change y x := by
  have hρ := h.odds
  have hs := h.mass
  have hy := h.base
  have hu := h.factor
  have hx := h.full
  rw [← mul_div_assoc, div_le_iff₀ hs, one_mul] at he
  have hn : 0 ≤ s - y := by nlinarith only [he, mul_nonneg hu hy.le]
  have hd : 0 < 2 * y + ρ * (s - y) := by positivity
  have ht : 0 < y + ρ / 2 * (s - y) := by positivity
  have hb : 0 ≤ ρ * (s - (1 + 2 * U) * y) := mul_nonneg hρ (sub_nonneg.mpr he)
  calc
    _ = ρ * (s - (1 + 2 * U) * y) / (2 * y + ρ * s) := by
      rw [fraction_ratio hρ hy hs]
      field_simp
    _ ≤ ρ * (s - (1 + 2 * U) * y) / (2 * y + ρ * (s - y)) :=
      div_le_div_of_nonneg_left hb hd (add_le_add le_rfl
        (mul_le_mul_of_nonneg_left (sub_le_self _ hy.le) hρ))
    _ = 1 - (1 + ρ * U) * y / (y + ρ / 2 * (s - y)) := by
      field_simp
      ring
    _ ≤ _ := by
      refine sub_le_sub le_rfl ?_
      rw [div_le_div_iff₀ hx ht]
      linarith only [mul_le_mul_of_nonneg_left h.lower hy.le]

/-- The odds and factor bound are fixed across records for this step.
No stochastic independence is required between the three statistics. -/
theorem Bounds.integral {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
    [IsProbabilityMeasure P] {Y X S : Ω → ℝ}
    (h : ∀ ω, Bounds (Y ω) (X ω) (S ω) ρ U)
    (hy : Integrable Y P) (hx : Integrable X P) (hs : Integrable S P) :
    Bounds (∫ ω, Y ω ∂P) (∫ ω, X ω ∂P) (∫ ω, S ω ∂P) ρ U := by
  have hp {f : Ω → ℝ} (hi : Integrable f P) (hf : ∀ ω, 0 < f ω) : 0 < ∫ ω, f ω ∂P := by
    rw [integral_pos_iff_support_of_nonneg (fun ω => (hf ω).le) hi,
      show Function.support f = Set.univ from Set.eq_univ_of_forall fun ω => (hf ω).ne',
      measure_univ]
    exact one_pos
  obtain ⟨ω, _⟩ := (ae_of_all P h).exists
  refine ⟨hp hy (fun ω => (h ω).base), hp hx (fun ω => (h ω).full),
    hp hs (fun ω => (h ω).mass), (h ω).odds, (h ω).factor, ?_, ?_⟩
  · have he := integral_mono (hy.add ((hs.sub hy).const_mul (ρ / 2)))
      (hx.const_mul (1 + ρ * U)) (fun ω => (h ω).lower)
    have hk : Integrable (fun ω => ρ / 2 * (S ω - Y ω)) P := (hs.sub hy).const_mul _
    simpa only [Pi.add_apply, Pi.sub_apply, integral_add hy hk,
      integral_const_mul, integral_sub hs hy] using he
  · have he := integral_mono hx (hy.add (hs.const_mul (ρ / 2))) (fun ω => (h ω).upper)
    simpa only [Pi.add_apply, integral_add hy (hs.const_mul _), integral_const_mul] using he

end Rati.SLT.ModelEffect
