/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeDensity

/-! # Testing near the likelihood cutoff

To locate the leading constant we need likelihood powers just above
and below one. Above one they control the posterior mass lost inside
the cutoff. Below one they control mass retained outside the cutoff
on records with a bounded likelihood maximum.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K : W → ℝ} {F : Ω → W → ℝ} {D : Ω → ℝ} {t c C p M : ℝ}
open scoped Topology

variable {a b s e : ℝ}

theorem loss_le_power {x z R : ℝ} (hx : 0 ≤ x) (hz : 0 ≤ z) (hR : 0 < R) (he : 0 < e) :
    x - x / (1 + z) ≤ x ^ (1 + e) / R ^ e + R * (z / (1 + z)) := by
  rcases le_total x R with hl | hl
  · have h : x - x / (1 + z) = x * (z / (1 + z)) := by field_simp; ring
    rw [h]
    exact (mul_le_mul_of_nonneg_right hl (by positivity)).trans
      (le_add_of_nonneg_left (by positivity))
  · have hp := hR.trans_le hl
    refine (sub_le_self x (by positivity)).trans (le_trans ?_
      (le_add_of_nonneg_right (by positivity)))
    rw [le_div_iff₀ (by positivity), Real.rpow_add hp, Real.rpow_one]
    exact mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hR.le hl he.le) hx

theorem below_power {x R : ℝ} (hx : 0 ≤ x) (hR : x ≤ R) (he : 0 < e) :
    x ≤ x ^ (1 - e) * R ^ e := by
  rcases hx.eq_or_lt with h | h
  · rw [← h]
    exact mul_nonneg (Real.rpow_nonneg (by simp) _) (Real.rpow_nonneg (hx.trans hR) _)
  calc
    _ = x ^ (1 - e) * x ^ e := by rw [← Real.rpow_add h, sub_add_cancel, Real.rpow_one]
    _ ≤ _ := mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hx hR he.le) (by positivity)

theorem Experiment.loss_bound (h : Experiment P S K t c C p M F D)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) {w : W} (hw : w ∈ S)
    {R : ℝ} (hR : 0 < R) (he : 0 < e)
    (hi : Integrable (fun ω => F ω w ^ (1 + e)) P) :
    1 - density P μ S F w ≤ (∫ ω, F ω w ^ (1 + e) ∂P) / R ^ e +
      R * (∫ ω, cost μ μ S (F ω) ∂P) := by
  have hu := h.integrable_cost hS hμ hμ
  conv_lhs => rw [← (h.mean w hw).2]
  rw [density, ← integral_sub (h.mean w hw).1 (h.integrable_kernel hS hμ hw),
    ← integral_div, ← integral_const_mul, ← integral_add (hi.div_const _) (hu.const_mul _)]
  exact integral_mono ((h.mean w hw).1.sub (h.integrable_kernel hS hμ hw))
    ((hi.div_const _).add (hu.const_mul _)) fun ω =>
    loss_le_power (h.nonneg ω w hw) (setIntegral_nonneg hS (h.nonneg ω)) hR he

omit [IsProbabilityMeasure P] in
theorem Experiment.kept_bound (h : Experiment P S K t c C p M F D)
    {G : Set Ω} {w : W} (hw : w ∈ S) {R : ℝ} (hR : 0 < R) (he : 0 < e)
    (hu : ∀ᵐ ω ∂P.restrict G, F ω w ≤ R)
    (hi : Integrable (fun ω => F ω w ^ (1 - e)) P) :
    (∫ ω in G, F ω w ∂P) ≤ (∫ ω, F ω w ^ (1 - e) ∂P) * R ^ e := by
  have hp : ∀ᵐ ω ∂P, 0 ≤ F ω w ^ (1 - e) :=
    ae_of_all _ fun ω => Real.rpow_nonneg (h.nonneg ω w hw) _
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (setIntegral_le_integral (s := G) hi hp)
    (by positivity))
  rw [← integral_mul_const]
  exact integral_mono_ae (h.mean w hw).1.restrict (hi.restrict.mul_const _)
    (hu.mono fun ω hω => below_power (h.nonneg ω w hw) hω he)

theorem inner_power (ha : 0 < a) (hb : a < b) :
    ∃ e > (0 : ℝ), ∃ r > (0 : ℝ), ∀ t > (1 : ℝ), ∀ x ≤ cutoff a t,
      Real.exp (((1 + e) * ((1 + e) - 1) + e ^ 2) * (t * x)) / (t ^ b) ^ e ≤ t ^ (-r) := by
  obtain ⟨e, he, he'⟩ := exists_between (div_pos (sub_pos.mpr hb) (show 0 < 2 * a by positivity))
  have hp : 0 < b - (1 + 2 * e) * a := by linarith only [(lt_div_iff₀ (by positivity)).mp he']
  refine ⟨e, he, e * (b - (1 + 2 * e) * a), by positivity, fun t ht x hx => ?_⟩
  have ht' := zero_lt_one.trans ht
  have hu : t * x ≤ a * Real.log t := by
    rw [mul_comm, ← le_div_iff₀ ht']
    exact hx
  rw [← Real.rpow_mul ht'.le, Real.rpow_def_of_pos ht', Real.rpow_def_of_pos ht',
    ← Real.exp_sub, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hu (show 0 ≤ e * (1 + 2 * e) by positivity)]

theorem outer_power (ha : 0 < a) (hb : a < b) :
    ∃ e ∈ Ioo (0 : ℝ) 1, ∃ r > (0 : ℝ), ∀ t > (1 : ℝ), ∀ x ≥ cutoff b t,
      Real.exp (((1 - e) * ((1 - e) - 1) + e ^ 2) * (t * x)) * (t ^ a) ^ e ≤ t ^ (-r) := by
  have hb' := ha.trans hb
  obtain ⟨e, he, he'⟩ := exists_between (div_pos (sub_pos.mpr hb) (show 0 < 2 * b by positivity))
  have hh := (lt_div_iff₀ (by positivity)).mp he'
  have hp : 0 < (1 - 2 * e) * b - a := by linarith only [hh]
  have hk : 0 < 1 - 2 * e := pos_of_mul_pos_left (by linarith : 0 < (1 - 2 * e) * b) hb'.le
  refine ⟨e, ⟨he, by linarith⟩, e * ((1 - 2 * e) * b - a), by positivity,
    fun t ht x hx => ?_⟩
  have ht' := zero_lt_one.trans ht
  have hu : b * Real.log t ≤ t * x := by
    rw [mul_comm t, ← div_le_iff₀ ht']
    exact hx
  rw [← Real.rpow_mul ht'.le, Real.rpow_def_of_pos ht', Real.rpow_def_of_pos ht',
    ← Real.exp_add, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hu (mul_pos he hk).le]

end Rati.SLT.Spike
