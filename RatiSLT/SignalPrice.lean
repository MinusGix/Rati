/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SignalScale
import RatiSLT.ModelEffectProfile

/-! # The odds where reward risk separates from signal risk -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Filter ProbabilityTheory Set
open scoped Topology
open ProductModel Rati.Learning

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool}
  {R S V : ℕ → ℝ} {p q c x : ℝ}
open SingularLearningTheory
open Atom
open ModelEffect

def criticalOdds (w p : ℝ) := p * (w ^ p / (p + 1))

theorem criticalOdds_pos {w : ℝ} (hw : 0 < w) (hp : 0 < p) :
    0 < criticalOdds w p := by unfold criticalOdds; positivity

theorem combinedShare_fraction {j ρ : ℝ} (hj : 0 < j) (hp : 0 < p) :
    combinedShare j ρ p = ModelEffect.fraction ρ (criticalOdds (rewardRadius j) p / 2) := by
  rw [combinedShare_eq hj, ModelEffect.fraction, mul_div_cancel₀ _ two_ne_zero,
    ← mul_div_mul_left _ _ hp.ne', mul_div_cancel₀ _ hp.ne', mul_add,
    mul_div_cancel₀ _ hp.ne', criticalOdds]

theorem combinedShare_limit_iff (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p)
    (hc : 0 ≤ c) :
    Tendsto (fun n => combinedShare (atomPrecision D V n) (S n) p)
      atTop (𝓝 (c / (1 + c))) ↔
    Tendsto (fun n => S n / criticalOdds (cutoffWidth D V n) p) atTop (𝓝 c) := by
  have hw := cutoff_valid ht h hs
  have hv : ∀ᶠ n in atTop, 0 < criticalOdds (cutoffWidth D V n) p / 2 :=
    hw.mono fun _ hn => half_pos (criticalOdds_pos hn.1.1 hp)
  have hh := fraction_limit_iff hv hs (mul_nonneg zero_le_two hc)
  rw [show 2 * c / (2 + 2 * c) = c / (1 + c) by rw [← mul_one_add,
    mul_div_mul_left _ _ two_ne_zero]] at hh
  have he : (fun n => combinedShare (atomPrecision D V n) (S n) p) =ᶠ[atTop]
      fun n => ModelEffect.fraction (S n) (criticalOdds (cutoffWidth D V n) p / 2) :=
    (h.window ht).basic.mono fun _ hn => combinedShare_fraction (zero_lt_one.trans hn.2.1) hp
  rw [tendsto_congr' he, hh]
  simp only [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc]
  constructor
  · intro h'
    have hh' := h'.const_mul (2 : ℝ)⁻¹
    simpa only [inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using hh'
  exact fun h' => h'.const_mul 2

theorem combinedShare_one_iff (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    Tendsto (fun n => combinedShare (atomPrecision D V n) (S n) p) atTop (𝓝 1) ↔
    Tendsto (fun n => S n / criticalOdds (cutoffWidth D V n) p) atTop atTop := by
  have hw := cutoff_valid ht h hs
  have hv : ∀ᶠ n in atTop, 0 < criticalOdds (cutoffWidth D V n) p / 2 :=
    hw.mono fun _ hn => half_pos (criticalOdds_pos hn.1.1 hp)
  have he : (fun n => combinedShare (atomPrecision D V n) (S n) p) =ᶠ[atTop]
      fun n => ModelEffect.fraction (S n) (criticalOdds (cutoffWidth D V n) p / 2) :=
    (h.window ht).basic.mono fun _ hn => combinedShare_fraction (zero_lt_one.trans hn.2.1) hp
  rw [tendsto_congr' he, fraction_one_iff hv hs]
  simp only [div_div_eq_mul_div, mul_comm _ (2 : ℝ), mul_div_assoc]
  constructor
  · intro h'
    have hh' := h'.const_mul_atTop (inv_pos.mpr zero_lt_two)
    simpa only [inv_mul_cancel_left₀ (two_ne_zero : (2 : ℝ) ≠ 0)] using hh'
  exact fun h' => h'.const_mul_atTop zero_lt_two

theorem price_log_zero (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (h : DominantAtom D V) (hs : ∀ᶠ n in atTop, 0 ≤ S n) (hp : 0 < p) :
    Tendsto (fun n => criticalOdds (cutoffWidth D V n) p *
      (-Real.log (cutoffWidth D V n))) atTop (𝓝 0) := by
  have hu : Tendsto (cutoffWidth D V) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨cutoffWidth_zero ht h, (cutoff_valid ht h hs).mono
      fun _ hn => hn.1.1⟩
  have hh := ((isLittleO_log_rpow_atTop hp).tendsto_div_nhds_zero.comp
    (tendsto_inv_nhdsGT_zero.comp hu)).const_mul (p / (p + 1))
  rw [mul_zero] at hh
  refine hh.congr' ?_
  filter_upwards [cutoff_valid ht h hs] with n hn
  simp only [Function.comp_apply, Real.log_inv, Real.inv_rpow hn.1.1.le,
    div_inv_eq_mul, criticalOdds]
  ring

theorem price_ratio {j ρ : ℝ} (hj : 0 < j) (hρ : 0 ≤ ρ) (hp : 0 < p) :
    let w := rewardRadius j
    let z := combinedShare j ρ p
    (1 + ρ * (-Real.log w)) * (w ^ (p + 1) / (p + 1)) /
      (w * (w ^ p / (p + 1) + ρ / p)) =
      1 - z + z * (criticalOdds w p * (-Real.log w)) := by
  have hw : 0 < rewardRadius j := by unfold rewardRadius; positivity
  dsimp only
  rw [combinedShare_eq hj, Real.rpow_add_one hw.ne', criticalOdds]
  have h₁ : 0 < rewardRadius j ^ p / (p + 1) + ρ / p := by positivity
  field_simp
  ring

end Rati.SLT.DiscountProbe.Local
