/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeEvents
import RatiSLT.VolumeConstant

/-! # The cost of powers of the discrepancy at an atom

A single volume law suffices for all powers. Order zero counts the
alternative model itself, including zero-discrepancy alternatives.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S : Set W}
  {K g : W → ℝ} {T : ℕ → ℝ} {F : ℕ → Ω → W → ℝ} {l m u v a b B : ℝ}
variable {c r : ℝ}

theorem cutoff_factor {t : ℝ} (ht : 1 < t) (hl : 0 < l) (m r : ℝ) :
    laplaceScale (l + r) (m + (l + r)) t * l ^ r =
      laplaceScale l (m + l) t * cutoff l t ^ r := by
  have hp := zero_lt_one.trans ht
  have hq := Real.log_pos ht
  rw [laplaceScale, laplaceScale, cutoff, Real.div_rpow (by positivity) hp.le,
    Real.mul_rpow hl.le hq.le, neg_add, Real.rpow_add hp,
    show m + (l + r) - 1 = (m + l - 1) + r by ring, Real.rpow_add hq, Real.rpow_neg hp.le r]
  ring

namespace Regular

theorem power (h : Regular P S K T F) (hm : HasLLCOn μ S K l m c)
    (hc : 0 < c) (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (hb : ∀ w ∈ S, K w ≤ B) (hr : 0 ≤ r) :
    Tendsto (fun n => (∫ ω, cost μ (weightedPrior μ (fun w => K w ^ r)) S (F n ω) ∂P) /
      laplaceScale (l + r) (m + (l + r)) (T n)) atTop
        (𝓝 (c * (l / (l + r)) * l ^ (l + r))) := by
  have hh := weightedPrior_constant hm hl hS hμ hK h₀ hr
  let H := max 1 (B ^ r)
  have hp : 1 ≤ H := le_max_left _ _
  refine h.leading (hm.hasLLCExponentsOn hc) hh (by positivity) hl hS hμ hK h₀
    (hK.pow_const _) (zero_le_one.trans hp) (fun w hw => ?_) hr le_rfl
  have hn := Real.rpow_nonneg (h₀ w hw) r
  exact ⟨hn, (Real.rpow_le_rpow (h₀ w hw) (hb w hw) hr).trans (le_max_right _ _),
    le_mul_of_one_le_left hn hp⟩

theorem probability (h : Regular P S K T F) (hm : HasLLCOn μ S K l m c)
    (hc : 0 < c) (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) :
    Tendsto (fun n => (∫ ω, cost μ μ S (F n ω) ∂P) / laplaceScale l (m + l) (T n))
      atTop (𝓝 (c * l ^ l)) := by
  have he := hm.hasLLCExponentsOn hc
  have hg : weightedPrior μ (fun _ => (1 : ℝ)) = μ := by simp [weightedPrior]
  have hv : HasLLCOn (weightedPrior μ (fun _ => (1 : ℝ))) S K l m c := by
    rw [hg]
    exact hm
  simpa only [hg] using h.leading he hv hc hl hS hμ hK h₀ measurable_const zero_le_one
    (r := 0) (fun _ _ => by simp) le_rfl (by simp)

/-- Average over the data and then condition on drawing an alternative.
Every normalized discrepancy moment has the beta(l, 1) limit. -/
theorem normalized_power (h : Regular P S K T F) (hm : HasLLCOn μ S K l m c)
    (hc : 0 < c) (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hb : ∀ w ∈ S, K w ≤ B) (hr : 0 ≤ r) :
    Tendsto (fun n => (∫ ω, cost μ (weightedPrior μ (fun w => K w ^ r)) S (F n ω) ∂P) /
      (∫ ω, cost μ μ S (F n ω) ∂P) / cutoff l (T n) ^ r)
      atTop (𝓝 (l / (l + r))) := by
  have hn := h.power hm hc hl hS hμ hK h₀ hb hr
  have hd := h.probability hm hc hl hS hμ hK h₀
  have ht := hn.div (hd.mul_const (l ^ r)) (by positivity)
  rw [Real.rpow_add hl, show c * (l / (l + r)) * (l ^ l * l ^ r) / (c * l ^ l * l ^ r) =
    l / (l + r) by field_simp] at ht
  refine ht.congr' ?_
  filter_upwards [h.grows.eventually (eventually_gt_atTop 1)] with n htn
  have he := cutoff_factor htn hl m r
  have hq : 0 < laplaceScale l (m + l) (T n) := laplaceScale_pos htn
  rw [Pi.div_apply, (eq_div_iff (Real.rpow_pos_of_pos hl _).ne').mpr he]
  simp only [div_eq_mul_inv, mul_inv_rev, inv_inv]
  field_simp

end Regular
end Rati.SLT.Spike
