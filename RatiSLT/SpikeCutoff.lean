/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeIndicator

/-! # A sharp cutoff for the averaged posterior at a prior atom

In weighted L¹ the alternative density can be replaced by the
sublevel indicator at l log(t)/t. The boundary uses the learning
coefficient l of the ordinary alternative prior, even for a weighted
volume of higher order.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S : Set W}
  {K g : W → ℝ} {T : ℕ → ℝ} {F : ℕ → Ω → W → ℝ} {l m u v a b B : ℝ}
variable {r c : ℝ}

theorem narrow_band (hl : 0 < l) (c u : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ Ioo 0 l, ∃ b > l, c * b ^ u - c * a ^ u < ε := by
  have h : Tendsto (fun x : ℝ => c * x ^ u) (𝓝 l) (𝓝 (c * l ^ u)) :=
    (tendsto_id.rpow_const (Or.inl hl.ne')).const_mul c
  have h₁ := h.mono_left (nhdsWithin_le_nhds (s := Iio l))
  have h₂ := h.mono_left (nhdsWithin_le_nhds (s := Ioi l))
  obtain ⟨a, ha, ha'⟩ := ((eventually_mem_set.mpr (Ioo_mem_nhdsLT hl)).and
    (h₁.eventually (lt_mem_nhds (show c * l ^ u - ε < c * l ^ u by linarith)))).exists
  obtain ⟨b, hb, hb'⟩ := ((eventually_mem_set.mpr self_mem_nhdsWithin).and
    (h₂.eventually (gt_mem_nhds (show c * l ^ u < ε + c * a ^ u by linarith)))).exists
  exact ⟨a, ha, b, hb, sub_lt_iff_lt_add.mpr hb'⟩

namespace Regular

theorem cutoff_l1 (h : Regular P S K T F) (hm : HasLLCExponentsOn μ S K l m)
    (hv : HasLLCOn (weightedPrior μ g) S K u v c) (hc : 0 < c)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K)
    (h₀ : ∀ w ∈ S, 0 ≤ K w) (hg : Measurable g) (hB : 0 ≤ B)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B ∧ g w ≤ B * K w ^ r) (hr : 0 ≤ r) (hu : u ≤ l + r) :
    Tendsto (fun n => (∫ w in S, |density P μ S (F n) w - keep K l (T n) w|
      ∂weightedPrior μ g) / laplaceScale u (v + u) (T n)) atTop (𝓝 0) := by
  let ν := weightedPrior μ g
  have hν : ν S ≠ ⊤ := weightedPrior_finite hS hμ fun w hw => (hb w hw).2.1
  have ht := h.grows.eventually (eventually_gt_atTop (1 : ℝ))
  apply tendsto_order.mpr
  constructor
  · intro x hx
    filter_upwards [ht] with n hn
    exact hx.trans_le (div_nonneg (integral_nonneg fun _ => abs_nonneg _)
      (laplaceScale_pos hn).le)
  intro ε hε
  obtain ⟨a, ⟨ha, ha'⟩, b, hbl, hs⟩ := narrow_band hl c u hε
  obtain ⟨E, hE, he⟩ := h.inner hm hl hS hμ hK h₀ ha ha'
  obtain ⟨L, hL, he'⟩ := h.outer (hv.hasLLCExponentsOn hc) hS hμ hK h₀ hg hB hb hr hl hu hbl
  obtain ⟨_, _, _, _, _, _, _, _, hex⟩ := h.basic
  have hx := (((volume_limit hv (hl.trans hbl)).comp h.grows).sub
    (((tendsto_const_nhds (x := (1 : ℝ))).sub hE).mul ((volume_limit hv ha).comp h.grows))).add hL
  rw [sub_zero, one_mul, add_zero] at hx
  filter_upwards [hx.eventually (gt_mem_nhds hs), ht, he, he', hex] with n hn ht' he₁ he₂ hfn
  obtain ⟨D, hf⟩ := hfn
  have hp : 0 < laplaceScale u (v + u) (T n) := laplaceScale_pos ht'
  have hlow := error_bound hS hν hK (hf.integrable_density hS hμ hν)
    (fun _ hw => hf.density_mem hS hμ hw) ht' ha'.le hbl.le he₁
  refine lt_of_le_of_lt (div_le_div_of_nonneg_right
    (hlow.trans (add_le_add_right he₂ _)) hp.le) ?_
  rw [add_div, sub_div, mul_div_cancel_right₀ _ hp.ne', mul_div_assoc]
  exact hn

end Regular
end Rati.SLT.Spike
