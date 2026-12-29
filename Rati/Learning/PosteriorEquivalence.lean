/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Learning.ConditionalExperiment
public import Mathlib.Probability.Kernel.Composition.AbsolutelyContinuous

/-! # When the posterior and prior have the same null sets

With mutually absolutely continuous observation laws the posterior
retains exactly the null sets of the prior. Conditioning this result
on an observable label describes the residual uncertainty in a
partially identifiable model.
-/

@[expose] public section
noncomputable section
namespace Rati.Learning.ConditionalExperiment

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal ProbabilityTheory

variable {W S T : Type*} [MeasurableSpace W] [MeasurableSpace S] [MeasurableSpace T]
    {ν : Measure W} [IsProbabilityMeasure ν] {L : W → T} {R : S → T}
    {K : Kernel W S} [IsMarkovKernel K]

variable [StandardBorelSpace W] [Nonempty W]

/-- Pass from the data-given-parameter description to the reverse
conditional laws. The reference need not be the observation marginal. -/
theorem posterior_ae_of_reference {Q : Measure S} [IsProbabilityMeasure Q]
    (h : ∀ᵐ w ∂ν, ae (K w) = ae Q) :
    ∀ᵐ s ∂(ν ⊗ₘ K).map Prod.snd, ae (condDistrib Prod.fst Prod.snd (ν ⊗ₘ K) s) = ae ν := by
  let J := ν ⊗ₘ K
  let B := condDistrib Prod.fst Prod.snd J
  have hp : J ≪ ν.prod Q := by
    rw [← Measure.compProd_const]
    exact Measure.AbsolutelyContinuous.compProd_right
      (h.mono fun _ he => Measure.ae_le_iff_absolutelyContinuous.mp he.le)
  have hq : ν.prod Q ≪ J := by
    rw [← Measure.compProd_const]
    exact Measure.AbsolutelyContinuous.compProd_right
      (h.mono fun _ he => Measure.ae_le_iff_absolutelyContinuous.mp he.ge)
  have he : J.map Prod.swap = J.map Prod.snd ⊗ₘ B :=
    (compProd_map_condDistrib measurable_snd.aemeasurable measurable_fst.aemeasurable).symm
  have h₁ := hp.map measurable_swap
  have h₂ := hq.map measurable_swap
  rw [he, Measure.prod_swap, ← Measure.compProd_const] at h₁ h₂
  have ht : J.map Prod.snd ≪ Q := Measure.absolutelyContinuous_of_compProd h₁
  filter_upwards [h₁.kernel_of_compProd, ht.ae_le h₂.kernel_of_compProd] with s h₃ h₄
  exact le_antisymm h₃.ae_le h₄.ae_le

theorem posterior_ae_of_equivalence
    (h : ∀ᵐ w ∂ν, ∀ᵐ z ∂ν, ae (K w) = ae (K z)) :
    ∀ᵐ s ∂(ν ⊗ₘ K).map Prod.snd, ae (condDistrib Prod.fst Prod.snd (ν ⊗ₘ K) s) = ae ν := by
  obtain ⟨w, hw⟩ := h.exists
  exact posterior_ae_of_reference (Q := K w) (hw.mono fun _ he => he.symm)


/-- A property may use the label and the parameter jointly. -/
theorem ae_label_iff (hL : Measurable L) {p : T → W → Prop}
    (hp : MeasurableSet {q : T × W | p q.1 q.2}) :
    (∀ᵐ t ∂ν.map L, ∀ᵐ w ∂condDistrib id L ν t, p t w) ↔ ∀ᵐ w ∂ν, p (L w) w := by
  rw [← Measure.ae_compProd_iff (p := fun q => p q.1 q.2) hp,
    compProd_map_condDistrib hL.aemeasurable aemeasurable_id,
    ae_map_iff (hL.prodMk measurable_id).aemeasurable hp]
  rfl

theorem ae_label_support [MeasurableEq T] (hL : Measurable L) :
    ∀ᵐ t ∂ν.map L, ∀ᵐ w ∂condDistrib id L ν t, L w = t :=
  (ae_label_iff hL (p := fun t w => L w = t)
    (measurableSet_eq_fun (hL.comp measurable_snd) measurable_fst)).mpr (.of_forall fun _ => rfl)

theorem ae_label_good (hL : Measurable L) {p : W → Prop} (h : ∀ᵐ w ∂ν, p w) :
    ∀ᵐ t ∂ν.map L, ∀ᵐ w ∂condDistrib id L ν t, p w := by
  apply Measure.ae_ae_of_ae_comp
  rwa [condDistrib_comp_map hL.aemeasurable aemeasurable_id, Measure.map_id]

omit [Nonempty W] in
theorem measurable_ae_eq {U : Type*} [MeasurableSpace U]
    (P Q : Kernel U W) [IsFiniteKernel P] [IsFiniteKernel Q] :
    MeasurableSet {u | ae (P u) = ae (Q u)} := by
  simp_rw [le_antisymm_iff, Measure.ae_le_iff_absolutelyContinuous]
  exact (P.measurableSet_absolutelyContinuous Q).inter (Q.measurableSet_absolutelyContinuous P)

variable [StandardBorelSpace S] [Nonempty S]

theorem ae_condition_first_iff (hL : Measurable L) {p : T → W × S → Prop}
    (hp : MeasurableSet {q : T × W × S | p q.1 q.2}) :
    (∀ᵐ t ∂ν.map L, ∀ᵐ x ∂condDistrib id L ν t ⊗ₘ K, p t x) ↔
      ∀ᵐ x ∂ν ⊗ₘ K, p (L x.1) x := by
  have hmap : (ν ⊗ₘ K).map (L ∘ Prod.fst) = ν.map L := by
    rw [← Measure.map_map hL measurable_fst]
    exact congrArg (Measure.map L) (Measure.fst_compProd _ _)
  have h := ae_label_iff (ν := ν ⊗ₘ K) (hL.comp measurable_fst) (p := p) hp
  rw [hmap] at h
  refine Iff.trans (eventually_congr ?_) h
  filter_upwards [condition_first (ν := ν) (K := K) hL] with t ht
  rw [ht]


/-- Conditional on the visible label, suppose almost every pair of
parameters has mutually absolutely continuous data laws. Then the
posterior has exactly the null sets of the prior given the label. -/
theorem posterior_ae_label (hL : Measurable L) (hR : Measurable R)
    (he : L ∘ Prod.fst =ᵐ[ν ⊗ₘ K] R ∘ Prod.snd)
    (ho : ∀ᵐ t ∂ν.map L, ∀ᵐ w ∂condDistrib id L ν t, ∀ᵐ z ∂condDistrib id L ν t,
      ae (K w) = ae (K z)) :
    ∀ᵐ x ∂ν ⊗ₘ K,
      ae (condDistrib Prod.fst Prod.snd (ν ⊗ₘ K) x.2) = ae (condDistrib id L ν (L x.1)) := by
  let B := condDistrib Prod.fst Prod.snd (ν ⊗ₘ K)
  let C := condDistrib id L ν
  have hm : MeasurableSet {q : T × W × S | ae (B q.2.2) = ae (C q.1)} :=
    measurable_ae_eq (B.comap (fun q : T × W × S => q.2.2) measurable_snd.snd)
      (C.comap Prod.fst measurable_fst)
  apply (ae_condition_first_iff (ν := ν) (K := K) hL
    (p := fun t x => ae (B x.2) = ae (C t)) hm).mp
  filter_upwards [posterior_given_label hL hR he, ho] with t ht ht'
  have h := posterior_ae_of_equivalence ht'
  exact ae_of_ae_map (p := fun s => ae (B s) = ae (C t)) measurable_snd.aemeasurable
    ((ht.and h).mono fun s hs => (congrArg ae hs.1.symm).trans hs.2)

theorem posterior_ae_on [MeasurableEq T] (hL : Measurable L) (hR : Measurable R)
    (he : L ∘ Prod.fst =ᵐ[ν ⊗ₘ K] R ∘ Prod.snd)
    {p : W → Prop} (hp : ∀ᵐ w ∂ν, p w)
    (ho : ∀ w z, p w → p z → L w = L z → ae (K w) = ae (K z)) :
    ∀ᵐ x ∂ν ⊗ₘ K,
      ae (condDistrib Prod.fst Prod.snd (ν ⊗ₘ K) x.2) = ae (condDistrib id L ν (L x.1)) := by
  apply posterior_ae_label hL hR he
  filter_upwards [ae_label_good hL hp, ae_label_support (ν := ν) hL] with t ht he'
  filter_upwards [ht, he'] with w hw hw'
  filter_upwards [ht, he'] with z hz hz'
  exact ho w z hw hz (hw'.trans hz'.symm)

end Rati.Learning.ConditionalExperiment
