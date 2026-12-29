/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.PosteriorEquivalence
import RatiSLT.PosteriorConcentration

/-! # The posterior after a label becomes observable

Two learners see the same actions. One starts with the original prior,
the other with the prior conditioned on the true label. They have the
same limiting posterior when the full stream reveals this label.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] {M : HistoryModel W}
    [StandardBorelSpace W] [Nonempty W] {ν : Measure W} [IsProbabilityMeasure ν]
    {T : Type*} [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] {g : W → T}
    {U : Type*} [MeasurableSpace U] [MeasurableEq U] {L : W → U}
open Rati.Learning.ConditionalExperiment

omit [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure ν] in
theorem Reveals.joint_label (h : M.Reveals ν L) (hL : Measurable L) :
    ∃ R : Stream → U, Measurable R ∧ L ∘ Prod.fst =ᵐ[M.joint ν] R ∘ Prod.snd := by
  obtain ⟨R, hR, he⟩ := h
  exact ⟨R, hR, Measure.ae_compProd_of_ae_ae
    (measurableSet_eq_fun (hL.comp measurable_fst) (hR.comp measurable_snd))
    (he.mono fun _ hw => hw.mono fun _ hs => hs.symm)⟩

theorem fullLaw_map (M : HistoryModel W) (ν : Measure W) [IsProbabilityMeasure ν]
    (hg : Measurable g) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, (M.fullLaw ν g s : Measure T) =
      (M.fullLaw ν id s : Measure W).map g := by
  have h := condDistrib_comp (μ := M.joint ν) measurable_snd.aemeasurable
    measurable_fst.aemeasurable hg
  apply Measure.ae_ae_of_ae_compProd (μ := ν) (κ := M.kernel)
    (p := fun p => (M.fullLaw ν g p.2 : Measure T) = (M.fullLaw ν id p.2 : Measure W).map g)
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable h] with p hp
  exact hp.trans (Kernel.map_apply _ hg _)

theorem Reveals.oracle_parameter (h : M.Reveals ν L) (hL : Measurable L) :
    ∀ᵐ t ∂ν.map L, let C := condDistrib id L ν t
      ∀ᵐ w ∂C, ∀ᵐ s ∂M.stream w, M.fullLaw C id s = M.fullLaw ν id s := by
  obtain ⟨R, hR, he⟩ := h.joint_label hL
  filter_upwards [posterior_given_label (ν := ν) (K := M.kernel) hL hR he] with t ht
  let C := condDistrib id L ν t
  apply Measure.ae_ae_of_ae_compProd (μ := C) (κ := M.kernel)
    (p := fun p => M.fullLaw C id p.2 = M.fullLaw ν id p.2)
  filter_upwards [ae_of_ae_map measurable_snd.aemeasurable ht] with p hp
  exact Subtype.ext hp

theorem Reveals.oracle_law (h : M.Reveals ν L) (hL : Measurable L) (hg : Measurable g) :
    ∀ᵐ t ∂ν.map L, let C := condDistrib id L ν t
      ∀ᵐ w ∂C, ∀ᵐ s ∂M.stream w, M.fullLaw C g s = M.fullLaw ν g s := by
  filter_upwards [h.oracle_parameter hL, ae_label_good hL (M.fullLaw_map ν hg)]
    with t ht ht'
  filter_upwards [ht, ht', M.fullLaw_map (condDistrib id L ν t) hg] with w hw hw' hw''
  filter_upwards [hw, hw', hw''] with s hs hs' hs''
  refine Subtype.ext (hs''.trans ?_)
  rw [hs]
  exact hs'.symm

/-- The two learners may use different priors, even mutually singular
ones. Almost surely under the conditional prior, their posterior laws
converge weakly to exactly the same distribution. -/
theorem Reveals.oracle_limit [TopologicalSpace T] [SecondCountableTopology T]
    [OpensMeasurableSpace T] (h : M.Reveals ν L) (hL : Measurable L) (hg : Measurable g) :
    ∀ᵐ t ∂ν.map L, let C := condDistrib id L ν t
      ∀ᵐ w ∂C, ∀ᵐ s ∂M.stream w,
        Tendsto (fun n => M.pathLaw ν g n s) atTop (𝓝 (M.fullLaw ν g s)) ∧
        Tendsto (fun n => M.pathLaw C g n s) atTop (𝓝 (M.fullLaw ν g s)) := by
  filter_upwards [h.oracle_law hL hg, ae_label_good hL (M.ae_weak_limit (ν := ν) hg)]
    with t ht ht'
  filter_upwards [ht, ht', M.ae_weak_limit (ν := condDistrib id L ν t) hg] with w hw hw' hw''
  filter_upwards [hw, hw', hw''] with s hs hs' hs''
  exact ⟨hs', hs ▸ hs''⟩

end Rati.SLT.BinaryEvidence.HistoryModel
