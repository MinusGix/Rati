/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeRegular
import RatiSLT.CentralControl

/-! # Simultaneous likelihood tests from the moment envelope

One test rejects an entire family. The type of the parameter space
and the dependence between horizons do not enter the test.
-/

noncomputable section
namespace Rati.SLT.Spike
open MeasureTheory Filter Set

variable {Ω W : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  {S : Set W} {K : W → ℝ} {T : ℕ → ℝ} {F : ℕ → Ω → W → ℝ}

theorem tests_of_envelope_at {U : ℕ → ℝ} (hU : Tendsto U atTop atTop)
    (ht : ∀ᶠ n in atTop, 0 ≤ T n)
    (h₀ : ∀ w ∈ S, 0 ≤ K w) (h : ∀ q ∈ Ioo (0 : ℝ) 1, HasMomentEnvelope P S K F T q) :
    HasTests P S U F := by
  intro a b hb hba
  have ha := hb.trans hba
  obtain ⟨E, α, β, hE, hα, hβ, he, c, hc, _, _, hx⟩ :=
    h (b / a) ⟨by positivity, (div_lt_one ha).mpr hba⟩
  obtain ⟨H, hH, hu⟩ := hE.bound
  have heq : (α + β) * b = a := by
    rw [div_mul_eq_mul_div, div_eq_one_iff_eq ha.ne'] at he
    rwa [mul_comm]
  refine ⟨H, hH, ?_⟩
  filter_upwards [ht, hU.eventually (eventually_gt_atTop 1), hx, hu] with n htn' hn hxn hu'
  have htn := zero_lt_one.trans hn
  simp only [one_mul] at hu'
  let A := {ω | U n ^ b ≤ Real.exp (E n ω)}
  let G := (toMeasurable P A)ᶜ
  have hg : MeasurableSet G := (measurableSet_toMeasurable P A).compl
  refine ⟨G, hg, ?_, ?_⟩
  · have hm := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => (Real.exp_pos _).le)
      hu'.1 (U n ^ b)
    rw [show Gᶜ = toMeasurable P A from compl_compl _, measureReal_def, measure_toMeasurable,
      Real.rpow_neg htn.le, ← div_eq_mul_inv, le_div_iff₀ (by positivity), mul_comm]
    exact hm.trans hu'.2
  · filter_upwards [ae_restrict_mem hg, ae_restrict_of_ae hxn] with ω hω hω'
    have hp : Real.exp (E n ω) ≤ U n ^ b :=
      le_of_not_ge fun hh => hω (subset_toMeasurable P A hh)
    rw [Real.rpow_def_of_pos htn, Real.exp_le_exp] at hp
    intro w hw
    refine (hω'.2 w hw).2.trans ?_
    rw [Real.rpow_def_of_pos htn, Real.exp_le_exp, ← heq]
    linarith only [mul_le_mul_of_nonneg_left hp (add_pos hα hβ).le,
      mul_nonneg hα.le hω'.1, mul_nonneg htn' (mul_nonneg hc.le (h₀ w hw))]

theorem tests_of_envelope (ht : Tendsto T atTop atTop)
    (h₀ : ∀ w ∈ S, 0 ≤ K w) (h : ∀ q ∈ Ioo (0 : ℝ) 1, HasMomentEnvelope P S K F T q) :
    HasTests P S T F :=
  tests_of_envelope_at ht (ht.eventually (eventually_ge_atTop 0)) h₀ h

end Rati.SLT.Spike
