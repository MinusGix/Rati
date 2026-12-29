/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.HistoryPosterior

/-! # Exactly when does the posterior concentrate?

Weak concentration at the true value needs no moment assumption. For
a real integrable target it is equivalent to almost sure consistency
of the posterior mean under the joint law.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {T : Type*} [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] {g : W → T}

variable {M}

/-- Given the entire history, the conditional distribution of a
recoverable statistic is a point mass at the actual statistic. -/
theorem Reveals.fullLaw_eq (h : M.Reveals ν g) (hm : Measurable g) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
      (M.fullLaw ν g s : Measure T) = Measure.dirac (g w) := by
  obtain ⟨R, hR, he⟩ := h
  have hj : g ∘ Prod.fst =ᵐ[M.joint ν] R ∘ Prod.snd :=
    Measure.ae_compProd_of_ae_ae
      (measurableSet_eq_fun (hm.comp measurable_fst) (hR.comp measurable_snd))
      (he.mono fun _ hw => hw.mono fun _ hs => hs.symm)
  have hd := condDistrib_comp_self (μ := M.joint ν) measurable_snd.aemeasurable hR
  rw [← condDistrib_congr_left hj] at hd
  apply Measure.ae_ae_of_ae_compProd (μ := ν) (κ := M.kernel)
    (p := fun p => (M.fullLaw ν g p.2 : Measure T) = Measure.dirac (g p.1))
  filter_upwards [hj, ae_of_ae_map measurable_snd.aemeasurable hd] with p hp he'
  exact he'.trans (congrArg Measure.dirac hp.symm)

theorem reveals_of_fullLaw_eq
    (h : ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
      (M.fullLaw ν g s : Measure T) = Measure.dirac (g w)) : M.Reveals ν g := by
  let K := condDistrib (g ∘ Prod.fst) Prod.snd (M.joint ν)
  let e := measurableEmbedding_embeddingReal T
  refine ⟨fun s => e.invFun (∫ t, embeddingReal T t ∂K s),
    e.measurable_invFun.comp
      ((measurable_embeddingReal T).stronglyMeasurable.integral_kernel (κ := K)).measurable, ?_⟩
  filter_upwards [h] with w hw
  filter_upwards [hw] with s hs
  change K s = Measure.dirac (g w) at hs
  rw [hs, integral_dirac]
  exact e.leftInverse_invFun _

variable [TopologicalSpace T] [SecondCountableTopology T] [BorelSpace T]

def Concentrates (M : HistoryModel W) (ν : Measure W) [IsProbabilityMeasure ν] (g : W → T) : Prop :=
  ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, Tendsto (fun n => M.pathLaw ν g n s) atTop
    (𝓝 (Measure.dirac (g w)).toProbabilityMeasure)

theorem Reveals.concentrates (h : M.Reveals ν g) (hm : Measurable g) : M.Concentrates ν g := by
  filter_upwards [M.ae_weak_limit hm, h.fullLaw_eq hm] with w hw hw'
  filter_upwards [hw, hw'] with s hs hs'
  rw [show (Measure.dirac (g w)).toProbabilityMeasure = M.fullLaw ν g s
    from Subtype.ext hs'.symm]
  exact hs

theorem concentrates_iff_reveals [T2Space (ProbabilityMeasure T)] (M : HistoryModel W)
    (hm : Measurable g) : M.Concentrates ν g ↔ M.Reveals ν g := by
  refine ⟨fun h => reveals_of_fullLaw_eq ?_, fun h => h.concentrates hm⟩
  filter_upwards [M.ae_weak_limit hm, h] with w hw hw'
  filter_upwards [hw, hw'] with s hs hs'
  exact congrArg ProbabilityMeasure.toMeasure (tendsto_nhds_unique hs hs')

theorem concentrates_iff_learns (M : HistoryModel W) {u : W → ℝ}
    (hm : Measurable u) (hi : Integrable u ν) :
    M.Concentrates ν u ↔ M.Learns ν u :=
  (M.concentrates_iff_reveals hm).trans (M.learns_iff_reveals hm hi).symm

omit [TopologicalSpace T] [SecondCountableTopology T] [BorelSpace T] [IsProbabilityMeasure ν] in
theorem Identifies.reveals_iff_factors {S : Type*} [MeasurableSpace S] {L : W → S}
    (h : M.Identifies ν L) : M.Reveals ν g ↔ Factors ν L g := by
  refine ⟨fun hg => ?_, h.1.of_factors⟩
  let e := measurableEmbedding_embeddingReal T
  obtain ⟨f, hf, he⟩ := h.2 _ (hg.comp (measurable_embeddingReal T))
  refine ⟨e.invFun ∘ f, e.measurable_invFun.comp hf, ?_⟩
  filter_upwards [he] with w hw
  exact (e.leftInverse_invFun _).symm.trans (congrArg e.invFun hw)

theorem Identifies.concentrates_iff {S : Type*} [MeasurableSpace S] {L : W → S}
    [T2Space (ProbabilityMeasure T)] (h : M.Identifies ν L) (hm : Measurable g) :
    M.Concentrates ν g ↔ Factors ν L g :=
  (M.concentrates_iff_reveals hm).trans h.reveals_iff_factors

theorem Separates.concentrates_iff [StandardBorelSpace W] [T2Space (ProbabilityMeasure T)]
    {S ι : Type*} [MeasurableSpace S] [MeasurableEq S] [Countable ι] {A : ι → Set S}
    {Z : Stream → S} (h : M.Separates ν Z A) (hm : Measurable g) :
    M.Concentrates ν g ↔ Factors (M.joint ν) (Z ∘ Prod.snd) (g ∘ Prod.fst) := by
  rw [M.concentrates_iff_reveals hm]
  constructor
  · intro hg
    let e := measurableEmbedding_embeddingReal T
    have he := measurable_embeddingReal T
    obtain ⟨f, hf, h'⟩ := (h.reveals_iff (he.comp hm)).mp (hg.comp he)
    refine ⟨e.invFun ∘ f, e.measurable_invFun.comp hf, ?_⟩
    filter_upwards [h'] with p hp
    exact (e.leftInverse_invFun _).symm.trans (congrArg e.invFun hp)
  · rintro ⟨f, hf, he⟩
    exact ⟨f ∘ Z, hf.comp h.1, Measure.ae_ae_of_ae_compProd he.symm⟩

end Rati.SLT.BinaryEvidence.HistoryModel
