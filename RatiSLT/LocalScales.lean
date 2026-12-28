/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.LocalProfile

/-! # Scaling the three-model decision cost

Allow separate deterministic or record-dependent units for the
numerator and denominator. In particular the latent term can alter
the limiting numerator long before it affects the denominator.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Local
open Rati.Learning MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ENNReal

variable {D : Design} {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω}
  [IsProbabilityMeasure P] {Y : (n : ℕ) → Fin n → Ω → Bool}
variable {α : Type*} {L : Filter α} {n : α → ℕ} {a : (i : α) → Fin (n i) → Bool} {z : ℝ}
variable {R S U V : α → ℝ} {b c k r v : ℝ}

private theorem scaled_eq {t : ℝ} (v z r ρ u : ℝ) :
    u / v * profile t z r ρ =
      (u / t * (1 + z ^ 2) + u * ρ / 2) /
        (v + (v * Real.sqrt t * r) * (2 / mass z) + v * ρ * Real.log t / 2) := by
  rw [profile, div_mul_div_comm]
  congr 1 <;> ring

/-- Scaled limit with no restriction tying the rates of the two odds
to each other. Only the limiting denominator must be nonzero. -/
theorem scaled_tendsto (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z))
    (hr : ∀ᶠ i in L, 0 ≤ R i) (hs : ∀ᶠ i in L, 0 ≤ S i)
    (h₁ : Tendsto (fun i => U i / time (D (n i))) L (𝓝 b))
    (h₂ : Tendsto (fun i => U i * S i) L (𝓝 c))
    (h₃ : Tendsto V L (𝓝 v))
    (h₄ : Tendsto (fun i => V i * root (D (n i)) * R i) L (𝓝 r))
    (h₅ : Tendsto (fun i => V i * S i * Real.log (time (D (n i)))) L (𝓝 k))
    (hp : 0 < v + r * (2 / mass z) + k / 2) :
    Tendsto (fun i => U i / V i *
      ProductModel.withNull (R i) (S i) (likelihood (D (n i)) (a i))) L
      (𝓝 ((b * (1 + z ^ 2) + c / 2) / (v + r * (2 / mass z) + k / 2))) := by
  have hN := (h₁.mul ((hz.pow 2).const_add 1)).add (h₂.div_const 2)
  have hM := (tendsto_const_nhds (x := (2 : ℝ))).div
    ((continuous_mass.tendsto z).comp hz) (mass_pos z).ne'
  have hD := (h₃.add (h₄.mul hM)).add (h₅.div_const 2)
  have hl := (hN.div hD hp.ne').mul (profile_tendsto hd ht hz hr hs)
  rw [mul_one] at hl
  refine hl.congr' ?_
  filter_upwards [hr, hs, (time_top ht).eventually (eventually_gt_atTop 1)] with
    i hri hsi hti
  simp only [Pi.div_apply, Function.comp_apply, root]
  rw [← scaled_eq, mul_assoc, mul_div_cancel₀ _ (profile_pos hti hri hsi).ne']

/-- The odds of the null against direct have a fixed positive limit. -/
theorem fixed_null (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z))
    (hr : 0 < r) (hR : Tendsto R L (𝓝 r)) (hs : ∀ᶠ i in L, 0 ≤ S i)
    (h₁ : Tendsto (fun i => U i / time (D (n i))) L (𝓝 b))
    (h₂ : Tendsto (fun i => U i * S i) L (𝓝 c))
    (h₃ : Tendsto (fun i => S i * Real.log (time (D (n i))) / root (D (n i))) L (𝓝 k))
    (hk : 0 ≤ k) :
    Tendsto (fun i => U i * root (D (n i)) *
      ProductModel.withNull (R i) (S i) (likelihood (D (n i)) (a i))) L
      (𝓝 ((b * (1 + z ^ 2) + c / 2) / (r * (2 / mass z) + k / 2))) := by
  have hv : Tendsto (fun i => (root (D (n i)))⁻¹) L (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (time_top ht)).inv_tendsto_atTop
  have he := scaled_tendsto hd ht hz (hR.eventually (le_mem_nhds hr)) hs h₁ h₂ hv
    (r := r) (k := k) (hR.congr fun i => by rw [inv_mul_cancel₀ (root_pos _).ne', one_mul])
    (h₃.congr fun i => by rw [div_eq_inv_mul, mul_assoc])
    (by have := mass_pos z; positivity)
  simpa only [zero_add, div_inv_eq_mul] using he

/-- Limit of the risk scaled by t√t at the odds threshold ρt → c. -/
def critical (r c z : ℝ) := mass z / (2 * r) * (1 + z ^ 2 + c / 2)

theorem critical_tendsto (hd : ∀ n i, |D n i| ≤ 1)
    (ht : Tendsto (fun i => strength (D (n i))) L atTop)
    (hz : Tendsto (fun i => tilt (D (n i)) (a i)) L (𝓝 z))
    (hr : 0 < r) (hR : Tendsto R L (𝓝 r)) (hs : ∀ᶠ i in L, 0 ≤ S i)
    (hc : Tendsto (fun i => time (D (n i)) * S i) L (𝓝 c)) :
    Tendsto (fun i => time (D (n i)) * root (D (n i)) *
      ProductModel.withNull (R i) (S i) (likelihood (D (n i)) (a i))) L
      (𝓝 (critical r c z)) := by
  have h₁ : Tendsto (fun i => time (D (n i)) / time (D (n i))) L (𝓝 1) :=
    tendsto_const_nhds.congr fun _ => (div_self (time_pos _).ne').symm
  have h₂ := (hc.mul (Real.isLittleO_log_id_atTop.tendsto_div_nhds_zero.comp
    (time_top ht))).div_atTop (Real.tendsto_sqrt_atTop.comp (time_top ht))
  have h₃ : Tendsto (fun i => S i * Real.log (time (D (n i))) / root (D (n i))) L (𝓝 0) := by
    refine h₂.congr fun i => ?_
    simp only [Function.comp_apply, id_eq, root]
    rw [mul_comm (time _), mul_assoc, mul_div_cancel₀ _ (time_pos _).ne']
  have he := fixed_null hd ht hz hr hR hs h₁ hc h₃ le_rfl
  rw [one_mul, zero_div, add_zero] at he
  rw [critical]
  convert he using 2
  have := mass_pos z
  field_simp

end Rati.SLT.DiscountProbe.Local
