/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.NullCalibration
import RatiSLT.SmallEffect
import RatiSLT.LocalFactor

/-! # The arithmetic model effect for varying null odds -/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open MeasureTheory Set ProductModel Rati.Learning Filter ProbabilityTheory
open scoped Topology


variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
  {D : Design} {Y : (n : ℕ) → Fin n → Ω → Bool} {n : ℕ} {r c : ℝ}
variable {R S : ℕ → ℝ} {ρ : ℝ}

def expectedRisk (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (r ρ : ℝ) :=
  ∫ ω, withNull r ρ (likelihood (D n) (fun i => Y n i ω)) ∂P

def expectedSlab (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (r : ℝ) :=
  ∫ ω, slab r (likelihood (D n) (fun i => Y n i ω)) ∂P

def arithmeticEffect (P : Measure Ω) (D : Design) (Y : (n : ℕ) → Fin n → Ω → Bool)
    (n : ℕ) (r ρ : ℝ) :=
  ModelEffect.change (expectedRisk P D Y n r 0) (expectedRisk P D Y n r ρ)

def allowance (t : ℝ) := Real.log t / 2 + Real.exp (1 / 2)

theorem allowance_zero : Tendsto (fun t => (1 + 2 * allowance t) / t) atTop (𝓝 0) := by
  have ht := Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.add
    ((tendsto_const_nhds (x := 1 + 2 * Real.exp (1 / 2))).div_atTop tendsto_id)
  rw [add_zero] at ht
  refine ht.congr fun _ => ?_
  simp only [id_eq, allowance]
  ring

theorem expected_bounds_of_slab (hx : IsProbeSample P (D n) 0 (Y n))
    (hr : 0 ≤ r) (hs : 0 ≤ ρ) {C : ℝ}
    (hu : ∀ a, slab r (likelihood (D n) a) * factor (likelihood (D n) a) ≤ C) :
    ModelEffect.Bounds (expectedRisk P D Y n r 0) (expectedRisk P D Y n r ρ)
      (expectedSlab P D Y n r) ρ C := by
  let F := fun ω => likelihood (D n) (fun i => Y n i ω)
  have hi (g : (ℝ → ℝ) → ℝ) : Integrable (fun ω => g (F ω)) P :=
    hx.joint_law.integrable_comp_of_integrable (g := fun a => g (likelihood (D n) a))
      Integrable.of_finite
  refine ModelEffect.Bounds.integral (fun ω => ?_) (hi (withNull r 0)) (hi (withNull r ρ))
    (hi (slab r))
  have hc : Continuous (F ω) := continuous_likelihood _ _
  have hp (x) : 0 < F ω x := likelihood_pos _ _ _
  have hslab := (slab_mem hc hp hr).1
  obtain ⟨hl, hh⟩ := withNull_bounds_slab hc hp hr hs (hu (fun i => Y n i ω))
  exact ⟨withNull_pos hc hp hr le_rfl, withNull_pos hc hp hr hs,
    hslab, hs, (mul_nonneg hslab.le (factor_pos hc hp).le).trans (hu _), hl, hh⟩

theorem expected_bounds (hx : IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ i, |D n i| ≤ 1) (ht : 1 ≤ strength (D n)) (hr : 0 ≤ r) (hs : 0 ≤ ρ) :
    ModelEffect.Bounds (expectedRisk P D Y n r 0) (expectedRisk P D Y n r ρ)
      (expectedSlab P D Y n r) ρ (allowance (time (D n))) := by
  refine expected_bounds_of_slab hx hr hs fun a => ?_
  have hc := continuous_likelihood (D n) a
  have hp := likelihood_pos (D n) a
  exact (mul_le_of_le_one_left (factor_pos hc hp).le (slab_mem hc hp hr).2).trans
    (factor_upper hd ht a)

theorem arithmetic_limit_iff (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c))
    {k : ℝ} (hk : 0 ≤ k) :
    Tendsto (fun n => arithmeticEffect P D Y n (R n) (S n)) atTop
      (𝓝 (c * k / (2 + c * k))) ↔
    Tendsto (fun n => (selected P D Y n (root (D n) * R n))⁻¹) atTop (𝓝 k) := by
  have hb : ∀ᶠ n in atTop, ModelEffect.Bounds (expectedRisk P D Y n (R n) 0)
      (expectedRisk P D Y n (R n) (S n)) (expectedSlab P D Y n (R n))
      (S n) (allowance (time (D n))) := by
    filter_upwards [ht.eventually (eventually_ge_atTop 1), hr, hs] with n hn h₁ h₂
    exact expected_bounds (hx n) (hd n) hn h₁ h₂
  have hv := he.mul (allowance_zero.comp (time_top (n := id) ht))
  rw [mul_zero] at hv
  refine (ModelEffect.small_limit_iff hb ?_ hc he hk).trans (tendsto_congr' ?_)
  · refine hv.congr fun n => ?_
    simp only [Function.comp_apply, id_eq]
    field_simp [(time_pos (D n)).ne']
  filter_upwards [hr] with n hn
  rw [selected_eq P D Y n hn]
  rfl

theorem arithmetic_calibration (hx : ∀ n, IsProbeSample P (D n) 0 (Y n))
    (hd : ∀ n i, |D n i| ≤ 1) (ht : Tendsto (fun n => strength (D n)) atTop atTop)
    (hr : ∀ᶠ n in atTop, 0 ≤ R n) (hs : ∀ᶠ n in atTop, 0 ≤ S n)
    (hc : 0 < c) (he : Tendsto (fun n => time (D n) * S n) atTop (𝓝 c)) :
    let J := fun n => arithmeticEffect P D Y n (R n) (S n)
    let W := fun n => root (D n) * R n
    (∀ a ≥ 0, Tendsto J atTop (𝓝 (c / (2 * normalSelected a + c))) ↔
      Tendsto W atTop (𝓝 a)) ∧ (Tendsto J atTop (𝓝 0) ↔ Tendsto W atTop atTop) := by
  intro J W
  have h := selected_curve hx hd ht
  have hw : ∀ᶠ n in atTop, 0 ≤ W n := hr.mono fun n hn => mul_nonneg (root_pos _).le hn
  constructor
  · intro a ha
    have hp := h.pos ha
    rw [show c / (2 * normalSelected a + c) =
      c * (normalSelected a)⁻¹ / (2 + c * (normalSelected a)⁻¹) by field_simp]
    exact (arithmetic_limit_iff hx hd ht hr hs hc he (inv_pos.mpr hp).le).trans (h.finite_iff hw ha)
  simpa only [mul_zero, zero_div] using
    (arithmetic_limit_iff hx hd ht hr hs hc he le_rfl).trans (h.zero_iff hw)

end Rati.SLT.DiscountProbe.Local
