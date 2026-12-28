/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ModelEffectLimit

/-! # When does ignoring a model matter?

The same zero and one tests apply to the change on a typical record
and the change in mean cost. Their odds scales can differ.
-/

noncomputable section
namespace Rati.SLT.ModelEffect
open MeasureTheory Rati.Learning Filter Asymptotics
open scoped ENNReal Topology

variable {ι : Type*} {L : Filter ι} {Y X S Z R U : ι → ℝ} {c : ℝ}

/-- The change vanishes exactly when the odds are negligible at the
specified scale. It approaches one exactly when they dominate the scale. -/
structure Transition (L : Filter ι) (effect relative : ι → ℝ) : Prop where
  zero : Tendsto effect L (𝓝 0) ↔ Tendsto relative L (𝓝 0)
  one : Tendsto effect L (𝓝 1) ↔ Tendsto relative L atTop

theorem Transition.congr {A B A' B' : ι → ℝ} (h : Transition L A B)
    (ha : A =ᶠ[L] A') (hb : B =ᶠ[L] B') : Transition L A' B' := by
  constructor
  · rw [← tendsto_congr' ha, ← tendsto_congr' hb, h.zero]
  · rw [← tendsto_congr' ha, ← tendsto_congr' hb, h.one]

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {x y s ρ : ℕ → Ω → ℝ} {v u : ℕ → ℝ}

/-- The model odds may be selected using the current record. -/
theorem random_transition
    (h : ∀ᶠ z in highProbability P atTop,
      Bounds (y z.1 z.2) (x z.1 z.2) (s z.1 z.2) (ρ z.1 z.2) (u z.1))
    (hv : ∀ᶠ n in atTop, 0 < v n)
    (hb : HasRateInProbability P (fun n ω => y n ω / s n ω) v)
    (ht : Tendsto (fun n => (1 + 2 * u n) * v n) atTop (𝓝 0)) :
    Transition (highProbability P atTop)
      (fun z => change (y z.1 z.2) (x z.1 z.2)) (fun z => ρ z.1 z.2 / v z.1) := by
  have hh : Tendsto (fun z => (1 + 2 * u z.1) * (y z.1 z.2 / s z.1 z.2))
      (highProbability P atTop) (𝓝 0) :=
    hb.small_product (X := fun z => 1 + 2 * u z.1) hv
      (h.mono fun _ he => by have := he.factor; positivity) (ht.comp (highProbability.fst P _))
  have he : ∀ᶠ z in highProbability P atTop, 0 ≤ ρ z.1 z.2 := h.mono fun _ h' => h'.odds
  exact ⟨(zero_iff h hh).trans (hb.ratio_zero_iff hv he),
    (one_iff h hh).trans (hb.ratio_top_iff hv he)⟩

theorem deterministic_transition {y x s ρ : ℕ → ℝ}
    (h : ∀ᶠ n in atTop, Bounds (y n) (x n) (s n) (ρ n) (u n))
    (hv : ∀ᶠ n in atTop, 0 < v n) (hb : (fun n => y n / s n) =Θ[atTop] v)
    (ht : Tendsto (fun n => (1 + 2 * u n) * v n) atTop (𝓝 0)) :
    Transition atTop (fun n => change (y n) (x n)) (fun n => ρ n / v n) := by
  have hu := ((isTheta_refl (fun n => 1 + 2 * u n) atTop).mul hb).tendsto_zero_iff.mpr ht
  have hd := (isTheta_refl ρ atTop).div hb
  refine ⟨(zero_iff h hu).trans hd.tendsto_zero_iff, (one_iff h hu).trans ?_⟩
  have he : (fun n => ‖ρ n / (y n / s n)‖) =ᶠ[atTop] fun n => ρ n / (y n / s n) := by
    filter_upwards [h] with n hn
    exact Real.norm_of_nonneg (div_nonneg hn.odds (div_pos hn.base hn.mass).le)
  have he' : (fun n => ‖ρ n / v n‖) =ᶠ[atTop] fun n => ρ n / v n := by
    filter_upwards [h, hv] with n hn hv
    exact Real.norm_of_nonneg (div_nonneg hn.odds hv.le)
  rw [← tendsto_congr' he, ← tendsto_congr' he']
  exact hd.tendsto_norm_atTop_iff

end Rati.SLT.ModelEffect
