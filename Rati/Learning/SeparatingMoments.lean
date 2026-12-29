/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Mathlib.MeasureTheory.Function.ContinuousMapDense
public import Mathlib.Topology.ContinuousMap.StoneWeierstrass

/-! # Determining a bounded residual by separating continuous tests

On a compactly supported finite measure, a separating algebra of real
continuous functions is dense for integrated absolute error. A residual
determined by the features and orthogonal to all such tests is zero.
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.SeparatingMoments

open MeasureTheory Set Filter
open scoped Topology

variable {T : Type*} [MetricSpace T] [MeasurableSpace T] [BorelSpace T]
    {A : Subalgebra ℝ C(T, ℝ)} {K : Set T} {μ : Measure T} [IsFiniteMeasure μ]

/-- Approximate any integrable function on the feature law. Only the
support needs a compact bound. -/
theorem approximate (hA : A.SeparatesPoints) (hK : IsCompact K) (hs : ∀ᵐ t ∂μ, t ∈ K)
    {f : T → ℝ} (hf : Integrable f μ) {ε : ℝ} (hε : 0 < ε) :
    ∃ a ∈ A, Integrable a μ ∧ (∫ t, ‖f t - a t‖ ∂μ) ≤ ε := by
  obtain ⟨g, hg, hgi⟩ := hf.exists_boundedContinuous_integral_sub_le (half_pos hε)
  let δ := ε / 2 / (μ.real univ + 1)
  have hp : 0 < μ.real univ + 1 := by positivity
  have hd : 0 < δ := by unfold δ; positivity
  obtain ⟨a, ha, h⟩ :=
    ContinuousMap.exists_mem_subalgebra_near_continuous_of_isCompact_of_separatesPoints
      hA g.toContinuousMap hK hd
  obtain ⟨B, hB⟩ := hK.exists_bound_of_continuousOn a.continuous.continuousOn
  have hi : Integrable a μ :=
    (integrable_const B).mono' a.continuous.aestronglyMeasurable (hs.mono fun t ht => hB t ht)
  refine ⟨a, ha, hi, ?_⟩
  have hi' : Integrable (fun t => ‖f t - g t‖) μ := (hf.sub hgi).norm
  calc
    _ ≤ ∫ t, ‖f t - g t‖ + δ ∂μ := by
      refine integral_mono_ae (hf.sub hi).norm (hi'.add (integrable_const _)) ?_
      filter_upwards [hs] with t ht
      exact (norm_sub_le_norm_sub_add_norm_sub (f t) (g t) (a t)).trans
        (add_le_add_right ((norm_sub_rev _ _).trans_le (h t ht).le) _)
    _ ≤ ε := by
      have he : δ * (μ.real univ + 1) = ε / 2 := div_mul_cancel₀ _ hp.ne'
      rw [integral_add hi' (integrable_const _), integral_const, smul_eq_mul]
      linarith

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} [IsFiniteMeasure ν]
    {V : W → T} {h : W → ℝ}

/-- Orthogonality to the algebra implies orthogonality to every
integrable function of the features. -/
theorem test (hA : A.SeparatesPoints) (hK : IsCompact K) (hV : Measurable V)
    (hs : ∀ᵐ w ∂ν, V w ∈ K) (hi : Integrable h ν) (hb : ∀ᵐ w ∂ν, ‖h w‖ ≤ 1)
    (hz : ∀ a ∈ A, (∫ w, h w * a (V w) ∂ν) = 0)
    {f : T → ℝ} (hm : Measurable f) (hf : Integrable (f ∘ V) ν) :
    (∫ w, h w * f (V w) ∂ν) = 0 := by
  have hK' : ∀ᵐ t ∂ν.map V, t ∈ K := (ae_map_iff hV.aemeasurable hK.measurableSet).mpr hs
  have hf' := (integrable_map_measure hm.aestronglyMeasurable hV.aemeasurable).mpr hf
  apply norm_le_zero_iff.mp
  refine le_of_forall_pos_le_add fun ε hε => ?_
  obtain ⟨a, ha, hai, he⟩ := approximate hA hK hK' hf' hε
  have hav := (integrable_map_measure a.continuous.aestronglyMeasurable hV.aemeasurable).mp hai
  have hsub : Integrable (fun w => f (V w) - a (V w)) ν := hf.sub hav
  have hmul := hsub.bdd_mul hi.aestronglyMeasurable hb
  have hl : (∫ w, h w * (f (V w) - a (V w)) ∂ν) = ∫ w, h w * f (V w) ∂ν := by
    simp_rw [mul_sub]
    rw [integral_sub _ _, hz a ha, sub_zero]
    · exact hf.bdd_mul hi.aestronglyMeasurable hb
    · exact hav.bdd_mul hi.aestronglyMeasurable hb
  have hm' : Measurable fun t => ‖f t - a t‖ := (hm.sub a.continuous.measurable).norm
  rw [integral_map hV.aemeasurable hm'.aestronglyMeasurable] at he
  rw [zero_add, ← hl]
  refine (norm_integral_le_integral_norm _).trans
    ((integral_mono_ae hmul.norm hsub.norm ?_).trans he)
  filter_upwards [hb] with w hw
  rw [norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) hw

/-- No nonzero bounded feature-dependent residual annihilates a separating
algebra on a compactly supported feature law. -/
theorem ae_zero (hA : A.SeparatesPoints) (hK : IsCompact K) (hV : Measurable V)
    (hs : ∀ᵐ w ∂ν, V w ∈ K) (hi : Integrable h ν) (hb : ∀ᵐ w ∂ν, ‖h w‖ ≤ 1)
    (hz : ∀ a ∈ A, (∫ w, h w * a (V w) ∂ν) = 0)
    (hf : ∃ f, Measurable f ∧ h =ᵐ[ν] f ∘ V) : h =ᵐ[ν] 0 := by
  obtain ⟨f, hm, he⟩ := hf
  have hl := test hA hK hV hs hi hb hz hm (hi.congr he)
  have hsq : (∫ w, h w * h w ∂ν) = 0 :=
    (integral_congr_ae (EventuallyEq.rfl.mul he)).trans hl
  have hh := (integral_eq_zero_iff_of_nonneg_ae
    (.of_forall fun w => mul_self_nonneg (h w)) (hi.bdd_mul hi.aestronglyMeasurable hb)).mp hsq
  filter_upwards [hh] with w hw
  exact mul_self_eq_zero.mp hw

end Rati.Learning.SeparatingMoments
