/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.SpikeExterior
import RatiSLT.SpikeRates

/-! # Negligible contribution beyond any enlarged cutoff -/

noncomputable section
namespace Rati.SLT.Spike
open SingularLearningTheory MeasureTheory Filter Set
open scoped ENNReal Topology

variable {Ω W : Type*} [MeasurableSpace Ω] [MeasurableSpace W]
  {P : Measure Ω} [IsProbabilityMeasure P] {μ ν : Measure W} {S : Set W}
  {K g : W → ℝ} {T : ℕ → ℝ} {F : ℕ → Ω → W → ℝ} {l m u v a b B : ℝ}
variable {r d : ℝ}

namespace Regular

/-- The basic exponential envelope alone discards the region outside
a sufficiently large multiple of log(t)/t, to arbitrary order. -/
theorem remote (h : Regular P S K T F)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤)
    (hg : Measurable g) (hB : 0 ≤ B) (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B) (u v : ℝ) :
    ∃ d > (0 : ℝ), ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      ∀ A ⊆ S, MeasurableSet A → (∀ w ∈ A, cutoff d (T n) < K w) →
        (∫ w in A, density P μ S (F n) w ∂weightedPrior μ g) ≤
          E n * laplaceScale u (v + u) (T n) := by
  obtain ⟨c, hc, C, _, p, hp, M, hM, he⟩ := h.basic
  obtain ⟨d, hd, hu⟩ := outside_cutoff hc hp u (v - 1)
  let ν := weightedPrior μ g
  have hν : ν S ≠ ⊤ := weightedPrior_finite hS hμ fun w hw => (hb w hw).2
  have ht := h.grows.eventually (eventually_gt_atTop (1 : ℝ))
  have hh := ((scale_div_zero_iff u (v - 1 + u) zero_lt_one ht).mpr h.grows).const_mul
    (ν.real S + B * M)
  rw [mul_zero, show v - 1 + u + 1 = v + u by ring] at hh
  refine ⟨d, hd, _, hh, ?_⟩
  filter_upwards [h.grows.eventually hu, he, ht] with n hn hfn htn
  obtain ⟨b, hb', hfar⟩ := hn
  obtain ⟨D, hf⟩ := hfn
  intro A ha hA hcut
  have hk := hf.kernel_region hS hμ hA ha hg hB (fun w hw => hb w (ha hw))
  refine (hf.far hS hμ hν hA ha hp hB hk fun w hw => hfar _ (hcut w hw)).trans ?_
  refine (mul_le_mul_of_nonneg_left hb' (by positivity)).trans_eq ?_
  rw [mul_assoc, div_mul_cancel₀ _ (laplaceScale_pos htn).ne']

theorem outer (h : Regular P S K T F)
    (hv : HasLLCExponentsOn (weightedPrior μ g) S K u v)
    (hS : MeasurableSet S) (hμ : μ S ≠ ⊤) (hK : Measurable K) (h₀ : ∀ w ∈ S, 0 ≤ K w)
    (hg : Measurable g) (hB : 0 ≤ B)
    (hb : ∀ w ∈ S, 0 ≤ g w ∧ g w ≤ B ∧ g w ≤ B * K w ^ r)
    (hr : 0 ≤ r) (hl : 0 < l) (hu : u ≤ l + r) (ha : l < a) :
    ∃ E : ℕ → ℝ, Tendsto E atTop (𝓝 0) ∧ ∀ᶠ n in atTop,
      (∫ w in S \ {w | K w ≤ cutoff a (T n)}, density P μ S (F n) w ∂weightedPrior μ g) ≤
        E n * laplaceScale u (v + u) (T n) := by
  have hb' (w : W) (hw : w ∈ S) := And.intro (hb w hw).1 (hb w hw).2.1
  obtain ⟨d, hd, E, hE, hfar⟩ := h.remote hS hμ hg hB hb' u v
  obtain ⟨L, hL, hmid⟩ := h.shell hv hS hμ hK h₀ hg hB (fun w hw =>
    ⟨(hb w hw).1, (hb w hw).2.2⟩) hr hl hu ha hd
  obtain ⟨_, _, _, _, _, _, _, _, he⟩ := h.basic
  have hs := hL.add hE
  rw [add_zero] at hs
  refine ⟨_, hs, ?_⟩
  filter_upwards [hfar, hmid, he] with n hf hm hn
  obtain ⟨D, hD⟩ := hn
  let A := S \ {w | K w ≤ cutoff a (T n)}
  let R := {w | K w ≤ cutoff d (T n)}
  have hA : MeasurableSet A := hS.diff (measurableSet_le hK measurable_const)
  have hR : MeasurableSet R := measurableSet_le hK measurable_const
  have hi := (hD.integrable_density hS hμ
    (weightedPrior_finite hS hμ fun w hw => (hb w hw).2.1)).mono_set (show A ⊆ S from sdiff_subset)
  rw [← integral_inter_add_sdiff hR hi, add_mul]
  exact add_le_add
    (hm (A ∩ R) (inter_subset_left.trans sdiff_subset) (hA.inter hR) fun w hw =>
      ⟨le_of_not_ge hw.1.2, hw.2⟩)
    (hf (A \ R) (sdiff_subset.trans sdiff_subset) (hA.diff hR) fun w hw => lt_of_not_ge hw.2)

end Regular
end Rati.SLT.Spike
