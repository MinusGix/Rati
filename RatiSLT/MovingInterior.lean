/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.MovingRemote

/-! # A moving atom preserves alternatives strictly inside the cutoff -/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S A : Set W}
  {K g : W → ℝ} {F : ℕ → Ω → W → ℝ}
  {T R U J : ℕ → ℝ} {l m u v a b c B r d : ℝ}

theorem at_cutoff {j t z : ℝ} (hu : 1 < u) (hj : 1 < j) (ht : t = j * Real.log u) :
    t * z / u ≤ cutoff a u ↔ z ≤ a / j := by
  have hp := zero_lt_one.trans hu
  have hq := zero_lt_one.trans hj
  rw [cutoff, div_le_div_iff_of_pos_right hp, ht, mul_right_comm,
    mul_le_mul_iff_left₀ (Real.log_pos hu), mul_comm, ← le_div_iff₀ hq]

theorem past_cutoff {j t z : ℝ} (hu : 1 < u) (hj : 1 < j) (ht : t = j * Real.log u) :
    cutoff a u ≤ t * z / u ↔ a / j ≤ z := by
  have hp := zero_lt_one.trans hu
  have hq := zero_lt_one.trans hj
  rw [cutoff, div_le_div_iff_of_pos_right hp, ht, mul_right_comm,
    mul_le_mul_iff_left₀ (Real.log_pos hu), mul_comm, ← div_le_iff₀ hq]

namespace Window

variable (hw : Window l m T R U J)
include hw

theorem inner (h : Regular P S K T F) (hm : HasLLCExponentsOn μ S K l m)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w) (ha : a ∈ Ioo (0 : ℝ) 1) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ w ∈ S, K w ≤ a / J n →
      1 - density P (relative μ (R n)) S (F n) w ≤ E n := by
  obtain ⟨b, hb, hb'⟩ := exists_between ha.2
  obtain ⟨e, he, s, hs, ht⟩ := inner_power ha.1 hb
  obtain ⟨κ, hκ, hu⟩ := h.powers (1 + e) (e ^ 2) (by positivity) (by positivity)
  obtain ⟨_, _, _, _, _, _, _, _, hx⟩ := h.basic
  have hcut := (tendsto_const_nhds (x := a)).div_atTop hw.narrows
  have hm' := hw.small h hm hl hS hμ hK h₀ hb'
  have hh := ((tendsto_rpow_neg_atTop hs).comp hw.grows).add hm'
  rw [add_zero] at hh
  refine ⟨_, hh, ?_⟩
  filter_upwards [hx, hu, hw.basic, hw.clock,
    hcut.eventually (gt_mem_nhds hκ)] with n hn hu' htn hclock hk
  obtain ⟨D, hd⟩ := hn
  intro w hmem hlow
  obtain ⟨hi, hi'⟩ := hu' w hmem (hlow.trans hk.le)
  have hp := zero_lt_one.trans htn.1
  have he' := ht _ htn.1 _ ((at_cutoff htn.1 htn.2.1 hclock).mpr hlow)
  rw [mul_div_cancel₀ _ hp.ne'] at he'
  exact (hd.loss_bound hS (relative_finite _ hμ) hmem (Real.rpow_pos_of_pos hp b) he hi).trans
    (add_le_add_left ((div_le_div_of_nonneg_right hi' (by positivity)).trans he') _)

end Window
end Rati.SLT.Spike
