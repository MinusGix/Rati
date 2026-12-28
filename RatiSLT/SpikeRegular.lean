/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeTilt

/-! # Assumptions for a sharp averaged posterior at an atom

The tests control the false alarm probability at a power threshold.
The local likelihood moments have the quadratic coefficient s(s-1)
of a Gaussian likelihood ratio, in units where t K is the local
Kullback-Leibler divergence. Only upper bounds are needed.
-/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S : Set W}
  {K g : W → ℝ} {T : ℕ → ℝ} {F : ℕ → Ω → W → ℝ} {l m u v a b B : ℝ}

def HasTests (P : Measure Ω) (S : Set W) (T : ℕ → ℝ) (F : ℕ → Ω → W → ℝ) : Prop :=
  ∀ a b : ℝ, 0 < b → b < a → ∃ H > (0 : ℝ), ∀ᶠ n in atTop,
    ∃ G : Set Ω, MeasurableSet G ∧ P.real Gᶜ ≤ H * T n ^ (-b) ∧
      ∀ᵐ ω ∂P.restrict G, ∀ w ∈ S, F n ω w ≤ T n ^ a

def LocalPowers (P : Measure Ω) (S : Set W) (K : W → ℝ)
    (T : ℕ → ℝ) (F : ℕ → Ω → W → ℝ) : Prop :=
  ∀ s δ : ℝ, 0 < s → 0 < δ → ∃ κ > (0 : ℝ), ∀ᶠ n in atTop, ∀ w ∈ S, K w ≤ κ →
    Integrable (fun ω => F n ω w ^ s) P ∧
      (∫ ω, F n ω w ^ s ∂P) ≤ Real.exp ((s * (s - 1) + δ) * (T n * K w))

structure Regular (P : Measure Ω) (S : Set W) (K : W → ℝ)
    (T : ℕ → ℝ) (F : ℕ → Ω → W → ℝ) : Prop where
  grows : Tendsto T atTop atTop
  basic : ∃ c > (0 : ℝ), ∃ C > (0 : ℝ), ∃ p > (0 : ℝ), ∃ M > (0 : ℝ),
    ∀ᶠ n in atTop, ∃ D : Ω → ℝ, Experiment P S K (T n) c C p M (F n) D
  tests : HasTests P S T F
  powers : LocalPowers P S K T F

namespace Regular

theorem small (h : Regular P S K T F) (hm : HasLLCExponentsOn μ S K l m)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K)
    (h₀ : ∀ w ∈ S, 0 ≤ K w) (hb : b < l) :
    Tendsto (fun n => T n ^ b * ∫ ω, cost μ μ S (F n ω) ∂P) atTop (𝓝 0) := by
  obtain ⟨c, hc, C, hC, p, hp, M, hM, he⟩ := h.basic
  obtain ⟨_, _, H, _, hh⟩ := probability_bounds hm hl hS hμ hK h₀ hc hC hp hM.le
  have hu := ((power_mul_scale (m + l) hb).comp h.grows).const_mul H
  rw [mul_zero] at hu
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu ?_ ?_
  · filter_upwards [he, h.grows.eventually (eventually_gt_atTop 0)] with n hn ht
    obtain ⟨D, hd⟩ := hn
    exact mul_nonneg (by positivity) (integral_nonneg fun ω =>
      (cost_self_mem hS (hd.nonneg ω)).1)
  · filter_upwards [he, h.grows.eventually hh, h.grows.eventually (eventually_gt_atTop 0)]
      with n hn hhn ht
    obtain ⟨D, hd⟩ := hn
    exact (mul_le_mul_of_nonneg_left (hhn P _ _ hd).2
      (Real.rpow_nonneg ht.le b)).trans_eq (mul_left_comm _ _ _)

/-- Throughout every strictly smaller sublevel set, the mass lost
to the posterior denominator tends uniformly to zero. -/
theorem inner (h : Regular P S K T F) (hm : HasLLCExponentsOn μ S K l m)
    (hl : 0 < l) (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K)
    (h₀ : ∀ w ∈ S, 0 ≤ K w) (ha : 0 < a) (hal : a < l) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop, ∀ w ∈ S,
      K w ≤ cutoff a (T n) → 1 - density P μ S (F n) w ≤ E n := by
  obtain ⟨b, hb, hb'⟩ := exists_between hal
  obtain ⟨e, he, r, hr, ht⟩ := inner_power ha hb
  obtain ⟨κ, hκ, hu⟩ := h.powers (1 + e) (e ^ 2) (by positivity) (by positivity)
  obtain ⟨_, _, _, _, _, _, _, _, hx⟩ := h.basic
  have hm' := h.small hm hl hS hμ hK h₀ hb'
  have hl' := ((tendsto_rpow_neg_atTop hr).comp h.grows).add hm'
  rw [add_zero] at hl'
  refine ⟨_, hl', ?_⟩
  filter_upwards [hx, hu, h.grows.eventually (eventually_gt_atTop 1),
    h.grows.eventually ((cutoff_tendsto ha).eventually (Ioo_mem_nhdsGT hκ))]
    with n hn hu' htn hk
  obtain ⟨D, hd⟩ := hn
  intro w hw hw'
  obtain ⟨hi, hi'⟩ := hu' w hw (hw'.trans hk.2.le)
  have hp := zero_lt_one.trans htn
  exact (hd.loss_bound hS hμ hw (Real.rpow_pos_of_pos hp b) he hi).trans
    (add_le_add_left ((div_le_div_of_nonneg_right hi' (by positivity)).trans
      (ht _ htn _ hw')) _)

end Regular
end Rati.SLT.Spike
