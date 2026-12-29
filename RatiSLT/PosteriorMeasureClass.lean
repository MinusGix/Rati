/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PosteriorLabel

/-! # Which events survive forever in the posterior?

If a measurable label is revealed by the history and the laws at
each fixed label are mutually absolutely continuous, the limiting
posterior and the prior conditioned on the label have the same null
sets. Their densities can differ.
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

/-- Equality of measure classes, simultaneously for all events. -/
def SameNullSets (M : HistoryModel W) (ν : Measure W) [IsProbabilityMeasure ν]
    (L : W → U) : Prop :=
  ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
    ae (M.fullLaw ν id s : Measure W) = ae (condDistrib id L ν (L w))

theorem Reveals.sameNullSets (h : M.Reveals ν L) (hL : Measurable L)
    {p : W → Prop} (hp : ∀ᵐ w ∂ν, p w)
    (ho : ∀ w z, p w → p z → L w = L z → ae (M.stream w) = ae (M.stream z)) :
    M.SameNullSets ν L := by
  obtain ⟨R, hR, he⟩ := h.joint_label hL
  exact Measure.ae_ae_of_ae_compProd
    (posterior_ae_on (ν := ν) (K := M.kernel) hL hR he hp ho)

/-- A revealed standard Borel label has a measurable modification,
so no independent proof of measurability of the true label is needed. -/
theorem Reveals.sameNullSets_of_ae [StandardBorelSpace U] (h : M.Reveals ν L)
    {p : W → Prop} (hp : ∀ᵐ w ∂ν, p w)
    (ho : ∀ w z, p w → p z → L w = L z → ae (M.stream w) = ae (M.stream z)) :
    M.SameNullSets ν L := by
  have hm := h.aemeasurable
  have he := hm.ae_eq_mk
  have h' := (h.congr he).sameNullSets hm.measurable_mk (hp.and he)
    (fun w z hw hz hL => ho w z hw.1 hz.1 (hw.2.trans (hL.trans hz.2.symm)))
  filter_upwards [he, h'] with w hw h'
  rw [condDistrib_congr_right he, hw]
  exact h'

omit [MeasurableEq U] in
theorem SameNullSets.target (h : M.SameNullSets ν L) (hL : AEMeasurable L ν)
    (hg : Measurable g) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
      ae (M.fullLaw ν g s : Measure T) = ae (condDistrib g L ν (L w)) := by
  have ht := condDistrib_comp (μ := ν) hL aemeasurable_id hg
  filter_upwards [h, M.fullLaw_map ν hg, ae_of_ae_map hL ht] with w hw hw' he
  filter_upwards [hw, hw'] with s hs hs'
  have he' : condDistrib g L ν (L w) = (condDistrib id L ν (L w)).map g :=
    he.trans (Kernel.map_apply _ hg _)
  rw [hs', he']
  exact le_antisymm ((Measure.ae_le_iff_absolutelyContinuous.mp hs.le).map hg).ae_le
    ((Measure.ae_le_iff_absolutelyContinuous.mp hs.ge).map hg).ae_le

omit [MeasurableEq U] [StandardBorelSpace W] [Nonempty W] in
theorem conditional_ac_of_joint_ac (hL : Measurable L) (hg : Measurable g)
    {ξ : Measure U} [SFinite ξ] {ρ : Measure T} [SFinite ρ]
    (hd : ν.map (fun w => (L w, g w)) ≪ ξ.prod ρ) :
    ∀ᵐ t ∂ν.map L, condDistrib g L ν t ≪ ρ := by
  obtain ⟨ρ', hρ', h₁, h₂⟩ := exists_isFiniteMeasure_absolutelyContinuous ρ
  have he : ν.map L ⊗ₘ condDistrib g L ν ≪ ξ ⊗ₘ Kernel.const U ρ' := by
    rw [compProd_map_condDistrib hL.aemeasurable hg.aemeasurable, Measure.compProd_const]
    exact hd.trans (Measure.AbsolutelyContinuous.rfl.prod h₁)
  exact he.kernel_of_compProd.mono fun _ ha => ha.trans h₂

omit [MeasurableEq U] in
theorem SameNullSets.density (h : M.SameNullSets ν L) (hL : Measurable L)
    (hg : Measurable g) {ξ : Measure U} [SFinite ξ] {ρ : Measure T} [SFinite ρ]
    (hd : ν.map (fun w => (L w, g w)) ≪ ξ.prod ρ) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, (M.fullLaw ν g s : Measure T) ≪ ρ := by
  filter_upwards [h.target hL.aemeasurable hg,
    ae_of_ae_map hL.aemeasurable (conditional_ac_of_joint_ac hL hg hd)] with w hw ht
  exact hw.mono fun _ he => (Measure.ae_le_iff_absolutelyContinuous.mp he.le).trans ht

end Rati.SLT.BinaryEvidence.HistoryModel
