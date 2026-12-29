/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RecoverableLabel
import Mathlib.Probability.Kernel.CondDistrib

/-! # Recoverable labels from overlap within the conditional prior

Condition on the label first. Two independent draws from the original
prior can have almost surely different labels, making comparisons of
unconditional draws uninformative.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] {M : HistoryModel W}
    {ν : Measure W} {g : W → ℝ} {n : ℕ}

variable {T : Type*} [MeasurableSpace T] {L : W → T}

theorem Reveals.aemeasurable [StandardBorelSpace T] (h : M.Reveals ν L) :
    AEMeasurable L ν := by
  apply (measurableEmbedding_embeddingReal T).aemeasurable_comp_iff.mp
  obtain ⟨f, hf, he⟩ := (h.comp (measurable_embeddingReal T)).factors
    (L := id) M.kernel (.of_forall fun _ => Measure.AbsolutelyContinuous.rfl)
  exact ⟨f, hf, he⟩

omit [MeasurableSpace T] in
/-- A common readout has to agree at any two truths whose laws overlap,
provided it succeeds almost surely at both. -/
theorem readout_eq_of_overlap {P Q : Measure Stream} {f : Stream → T} {x y : T}
    (h : ¬ P ⟂ₘ Q) (hp : ∀ᵐ s ∂P, f s = x) (hq : ∀ᵐ s ∂Q, f s = y) : x = y := by
  by_contra hne
  apply h
  refine Measure.MutuallySingular.mk (ae_iff.mp hp) (ae_iff.mp hq) fun s _ => ?_
  by_cases he : f s = x
  · exact Or.inr fun he' => hne (he.symm.trans he')
  · exact Or.inl he

variable [StandardBorelSpace W] [Nonempty W] [IsProbabilityMeasure ν]

/-- Redrawing a parameter given the actual label preserves any almost
sure property, even if the label has a diffuse distribution. -/
theorem ae_resample (hL : AEMeasurable L ν) {p : W → Prop} (h : ∀ᵐ w ∂ν, p w) :
    ∀ᵐ w ∂ν, ∀ᵐ z ∂condDistrib id L ν (L w), p z := by
  refine ae_of_ae_map hL (p := fun t => ∀ᵐ z ∂condDistrib id L ν t, p z) ?_
  apply Measure.ae_ae_of_ae_comp
  rwa [condDistrib_comp_map hL aemeasurable_id, Measure.map_id]

theorem ae_same_label [MeasurableEq T] (hL : AEMeasurable L ν) :
    ∀ᵐ w ∂ν, ∀ᵐ z ∂condDistrib id L ν (L w), L z = L w := by
  have he : ∀ᵐ w ∂ν, ∀ᵐ z ∂condDistrib id L ν (L w), hL.mk L z = L w := by
    refine ae_of_ae_map hL (p := fun t => ∀ᵐ z ∂condDistrib id L ν t, hL.mk L z = t) ?_
    apply Measure.ae_ae_of_ae_compProd (p := fun p => hL.mk L p.2 = p.1)
    rw [compProd_map_condDistrib hL aemeasurable_id]
    exact (ae_map_iff (hL.prodMk aemeasurable_id)
      (measurableSet_eq_fun (hL.measurable_mk.comp measurable_snd) measurable_fst)).mpr
        hL.ae_eq_mk.symm
  filter_upwards [he, ae_resample hL hL.ae_eq_mk] with w hw hw'
  filter_upwards [hw, hw'] with z hz hz'
  exact hz'.trans hz

theorem factors_of_resample (hL : AEMeasurable L ν) (hg : AEMeasurable g ν)
    (h : ∀ᵐ w ∂ν, ∀ᵐ z ∂condDistrib id L ν (L w), g z = g w) :
    Factors ν L g := by
  let K := condDistrib id L ν
  refine ⟨fun t => ∫ z, hg.mk g z ∂K t,
    (hg.measurable_mk.stronglyMeasurable.integral_kernel (κ := K)).measurable, ?_⟩
  filter_upwards [h, ae_resample hL hg.ae_eq_mk] with w hw he
  have ha : hg.mk g =ᵐ[K (L w)] (fun _ => g w) := by
    filter_upwards [hw, he] with z hz hz'
    exact hz'.symm.trans hz
  change g w = ∫ z, hg.mk g z ∂K (L w)
  rw [integral_congr_ae ha]
  simp

theorem factors_iff_resample [MeasurableEq T] (hL : AEMeasurable L ν)
    (hg : AEMeasurable g ν) :
    Factors ν L g ↔ ∀ᵐ w ∂ν, ∀ᵐ z ∂condDistrib id L ν (L w), g z = g w := by
  refine ⟨?_, factors_of_resample hL hg⟩
  rintro ⟨f, _, h⟩
  filter_upwards [h, ae_resample hL h, ae_same_label hL] with w hw hz he
  filter_upwards [hz, he] with z hz' he'
  exact hz'.trans ((congrArg f he').trans hw.symm)

theorem Reveals.factors_of_overlap (h : M.Reveals ν g) (hL : AEMeasurable L ν)
    (ho : ∀ᵐ w ∂ν, ∀ᵐ z ∂condDistrib id L ν (L w), ¬ M.stream w ⟂ₘ M.stream z) :
    Factors ν L g := by
  refine factors_of_resample hL h.aemeasurable ?_
  obtain ⟨R, _, h⟩ := h
  filter_upwards [h, ae_resample hL h, ho] with w hw hz ho'
  filter_upwards [hz, ho'] with z h₁ h₂
  exact (readout_eq_of_overlap h₂ hw h₁).symm

theorem Reveals.identifies_of_overlap [StandardBorelSpace T] (h : M.Reveals ν L)
    (ho : ∀ᵐ w ∂ν, ∀ᵐ z ∂condDistrib id L ν (L w), ¬ M.stream w ⟂ₘ M.stream z) :
    M.Identifies ν L :=
  ⟨h, fun _ hg => hg.factors_of_overlap h.aemeasurable ho⟩

/-- Pairwise overlap within each label on any set of full prior measure
is sufficient. The laws need not be equal or mutually absolutely continuous. -/
theorem Reveals.identifies_on [StandardBorelSpace T] (h : M.Reveals ν L)
    {p : W → Prop} (hp : ∀ᵐ w ∂ν, p w)
    (ho : ∀ w z, p w → p z → L w = L z → ¬ M.stream w ⟂ₘ M.stream z) :
    M.Identifies ν L := by
  apply h.identifies_of_overlap
  filter_upwards [hp, ae_resample h.aemeasurable hp,
    ae_same_label h.aemeasurable] with w hw hz he
  filter_upwards [hz, he] with z hz' he'
  exact ho w z hw hz' he'.symm

end Rati.SLT.BinaryEvidence.HistoryModel
