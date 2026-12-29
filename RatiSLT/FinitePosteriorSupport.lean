/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorLabel

/-! # Singular posteriors with a common weak limit

A finite record preserves absolute continuity with respect to the
prior. Revealing an atomless label in advance can put two posteriors
on disjoint supports at *every* finite time even though both converge
weakly to the same random measure.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] {M : HistoryModel W}
    {ν : Measure W} [IsProbabilityMeasure ν] {T : Type*} [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] {g : W → T}
    {U : Type*} [MeasurableSpace U] [MeasurableEq U] {L : W → U}
open Rati.Learning.ConditionalExperiment

theorem countable_observation_ac {Ω A : Type*} [MeasurableSpace Ω] [MeasurableSpace A]
    [Countable A] [MeasurableSingletonClass A] {P : Measure Ω} [IsFiniteMeasure P]
    {X : Ω → A} {Y : Ω → T} (hx : Measurable X) (hy : Measurable Y) :
    ∀ᵐ a ∂P.map X, condDistrib Y X P a ≪ P.map Y := by
  refine ae_iff_of_countable.mpr fun a ha => Measure.AbsolutelyContinuous.mk ?_
  intro B hB hz
  rw [condDistrib_apply_of_ne_zero hx hy a ha, Measure.map_apply (hx.prodMk hy)
    ((measurableSet_singleton a).prod hB)]
  rw [Measure.map_apply hy hB] at hz
  exact mul_eq_zero_of_right _ (measure_mono_null (fun ω hω => hω.2) hz)

theorem pathLaw_ac (M : HistoryModel W) (ν : Measure W) [IsProbabilityMeasure ν]
    (hg : Measurable g) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, ∀ n, (M.pathLaw ν g n s : Measure T) ≪ ν.map g := by
  apply Measure.ae_ae_of_ae_compProd (μ := ν) (κ := M.kernel)
    (p := fun p => ∀ n, (M.pathLaw ν g n p.2 : Measure T) ≪ ν.map g)
  refine ae_all_iff.mpr fun n => ?_
  have h := countable_observation_ac (P := M.joint ν)
    (measurable_observations n) (hg.comp measurable_fst)
  rw [← Measure.map_map hg measurable_fst, (M.fst_preserving ν).map_eq] at h
  exact ae_of_ae_map (measurable_observations n).aemeasurable h

theorem Reveals.singular_until_limit (h : M.Reveals ν g) (hg : Measurable g)
    [NullSingletonClass (ν.map g)] :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, ∀ n,
      (M.pathLaw ν g n s : Measure T) ⟂ₘ (M.fullLaw ν g s : Measure T) := by
  filter_upwards [M.pathLaw_ac ν hg, h.fullLaw_eq hg] with w hw hw'
  filter_upwards [hw, hw'] with s hs hs' n
  rw [hs']
  exact ⟨{g w}, measurableSet_singleton _, hs n (measure_singleton _), by simp⟩

variable [StandardBorelSpace W] [Nonempty W]

theorem prior_singular_given_label (hL : Measurable L) [NullSingletonClass (ν.map L)] :
    ∀ᵐ t ∂ν.map L, ν ⟂ₘ condDistrib id L ν t := by
  filter_upwards [ae_label_support (ν := ν) hL] with t ht
  have h₀ := measure_singleton (μ := ν.map L) t
  rw [Measure.map_apply hL (measurableSet_singleton t)] at h₀
  exact ⟨L ⁻¹' {t}, hL (measurableSet_singleton t), h₀, ae_iff.mp ht⟩

/-- Both posteriors are evaluated on the very same finite record. -/
theorem oracle_singular (M : HistoryModel W) (hL : Measurable L)
    [NullSingletonClass (ν.map L)] :
    ∀ᵐ t ∂ν.map L, let C := condDistrib id L ν t
      ∀ᵐ w ∂C, ∀ᵐ s ∂M.stream w, ∀ n,
        (M.pathLaw ν id n s : Measure W) ⟂ₘ (M.pathLaw C id n s : Measure W) := by
  have h (ρ : Measure W) [IsProbabilityMeasure ρ] := M.pathLaw_ac ρ measurable_id
  simp only [Measure.map_id] at h
  filter_upwards [prior_singular_given_label (ν := ν) hL, ae_label_good hL (h ν)]
    with t ht ht'
  filter_upwards [ht', h (condDistrib id L ν t)] with w hw hw'
  filter_upwards [hw, hw'] with s hs hs' n
  exact ht.mono_ac (hs n) (hs' n)

end Rati.SLT.BinaryEvidence.HistoryModel
