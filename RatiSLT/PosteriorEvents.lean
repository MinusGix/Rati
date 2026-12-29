/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorMeasureClass

/-! # Posterior probabilities of fixed events

The probability of each fixed measurable event converges, even if its
boundary has positive limiting mass. The exceptional set for convergence
can depend on the event. The comparison of null sets at the limit is
simultaneous for all measurable events.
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

theorem ae_event_limit (M : HistoryModel W) (ν : Measure W) [IsProbabilityMeasure ν]
    (hg : Measurable g) {A : Set T} (hA : MeasurableSet A) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
      Tendsto (fun n => (M.pathLaw ν g n s : Measure T).real A) atTop
        (𝓝 ((M.fullLaw ν g s : Measure T).real A)) := by
  have h : Measurable (g ∘ (Prod.fst : W × Stream → W)) := hg.comp measurable_fst
  have hn (n : ℕ) := condDistrib_ae_eq_condExp (μ := M.joint ν)
    (measurable_observations n) h hA
  have hl := condDistrib_ae_eq_condExp (μ := M.joint ν) measurable_snd h hA
  have ht := tendsto_ae_condExp (μ := M.joint ν) (ℱ := records)
    (((g ∘ Prod.fst) ⁻¹' A).indicator (fun _ => (1 : ℝ)))
  rw [records_sup] at ht
  apply Measure.ae_ae_of_ae_compProd (κ := M.kernel) (μ := ν)
    (p := fun p => Tendsto (fun n => (M.pathLaw ν g n p.2 : Measure T).real A)
      atTop (𝓝 ((M.fullLaw ν g p.2 : Measure T).real A)))
  filter_upwards [ae_all_iff.mpr hn, hl, ht] with p hp hp' hpt
  rw [← hp'] at hpt
  exact hpt.congr fun n => (hp n).symm

omit [StandardBorelSpace T] [Nonempty T] in
theorem ae_eq_measure_zero {P Q : Measure T} (he : ae P = ae Q) (A : Set T) :
    P A = 0 ↔ Q A = 0 :=
  ⟨fun h => Measure.ae_le_iff_absolutelyContinuous.mp he.ge h,
    fun h => Measure.ae_le_iff_absolutelyContinuous.mp he.le h⟩

variable [StandardBorelSpace W] [Nonempty W]

omit [MeasurableEq U] in
theorem SameNullSets.events (h : M.SameNullSets ν L) (hL : AEMeasurable L ν)
    (hg : Measurable g) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, ∀ A : Set T,
      (M.fullLaw ν g s : Measure T) A = 0 ↔ condDistrib g L ν (L w) A = 0 :=
  (h.target hL hg).mono fun _ hw => hw.mono fun _ hs => ae_eq_measure_zero hs

omit [MeasurableEq U] in
theorem SameNullSets.event_vanishes (h : M.SameNullSets ν L) (hL : AEMeasurable L ν)
    (hg : Measurable g) {A : Set T} (hA : MeasurableSet A) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
      Tendsto (fun n => (M.pathLaw ν g n s : Measure T).real A) atTop (𝓝 0) ↔
        condDistrib g L ν (L w) A = 0 := by
  filter_upwards [M.ae_event_limit ν hg hA, h.events hL hg] with w hw hw'
  filter_upwards [hw, hw'] with s hs he
  rw [← he A, ← measureReal_eq_zero_iff]
  exact ⟨fun h₀ => tendsto_nhds_unique hs h₀, fun h₀ => h₀ ▸ hs⟩

end Rati.SLT.BinaryEvidence.HistoryModel
