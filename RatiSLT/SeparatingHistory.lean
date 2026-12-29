/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ConditionalIdentification

/-! # Extracting everything that can be learned exactly

A random observation summary may reveal more on some histories than on
others. If a countable collection of tests on it separates every singular
pair of stream laws, then any exactly learnable statistic is a measurable
function of this summary under the joint law. This does not require an
equivalence relation on overlapping parameters.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {g : W → ℝ} {n : ℕ}

variable {T ι : Type*} [MeasurableSpace T] {Z : Stream → T} {A : ι → Set T}

theorem ae_fst {p : W → Prop} (h : ∀ᵐ w ∂ν, p w) : ∀ᵐ x ∂M.joint ν, p x.1 :=
  ae_of_ae_map (M.fst_preserving ν).measurable.aemeasurable
    (p := p) (by rwa [(M.fst_preserving ν).map_eq])

omit [IsProbabilityMeasure ν] in
/-- A measurable test which is almost surely true at a parameter is
true on the sampled path, for almost every joint draw. -/
theorem ae_test {B : Set Stream} (hB : MeasurableSet B) :
    ∀ᵐ x ∂M.joint ν, (∀ᵐ s ∂M.stream x.1, s ∈ B) → x.2 ∈ B := by
  refine Measure.ae_compProd_of_ae_ae ?_ ?_
  · simp_rw [ae_iff]
    exact (measurableSet_eq_fun
      ((M.kernel.measurable_coe hB.compl).comp measurable_fst) measurable_const).imp
        (measurable_snd hB)
  · exact .of_forall fun w => by
      by_cases h : ∀ᵐ s ∂M.stream w, s ∈ B
      · exact h.mono fun _ hs _ => hs
      · exact .of_forall fun _ hh => False.elim (h hh)

/-- Tests are taken from one fixed collection, independent of the unknown truth. -/
def Separates (ν : Measure W) (Z : Stream → T) (A : ι → Set T) : Prop :=
  Measurable Z ∧ (∀ i, MeasurableSet (A i)) ∧ ∃ p : W → Prop, (∀ᵐ w ∂ν, p w) ∧
    ∀ w z, p w → p z → M.stream w ⟂ₘ M.stream z →
      ∃ i, (∀ᵐ s ∂M.stream w, Z s ∈ A i) ∧ (∀ᵐ s ∂M.stream z, Z s ∉ A i)

variable {M} [Countable ι]

/-- On one full-measure set, equal summaries imply overlap. The two
draws in this assertion are arbitrary members of that set. -/
theorem Separates.overlap (h : M.Separates ν Z A) :
    ∃ good : W × Stream → Prop, (∀ᵐ x ∂M.joint ν, good x) ∧
      ∀ x y, good x → good y → Z x.2 = Z y.2 → ¬ M.stream x.1 ⟂ₘ M.stream y.1 := by
  obtain ⟨hZ, hA, p, hp, h⟩ := h
  have he (i : ι) := (M.ae_test (ν := ν) (hZ (hA i))).and
    (M.ae_test (ν := ν) (hZ (hA i)).compl)
  refine ⟨_, (M.ae_fst hp).and (ae_all_iff.mpr he), ?_⟩
  intro x y hx hy heq hs
  obtain ⟨i, h₁, h₂⟩ := h x.1 y.1 hx.1 hy.1 hs
  have hm : Z x.2 ∈ A i := (hx.2 i).1 h₁
  exact (hy.2 i).2 h₂ (show Z y.2 ∈ A i from heq ▸ hm)

variable [StandardBorelSpace W] [MeasurableEq T]

theorem Separates.reveals_iff (h : M.Separates ν Z A) (hm : Measurable g) :
    M.Reveals ν g ↔ Factors (M.joint ν) (Z ∘ Prod.snd) (g ∘ Prod.fst) := by
  constructor
  · rintro ⟨R, _, hr⟩
    let _ : Nonempty W := ⟨hr.exists.choose⟩
    have hZ := (h.1.comp (measurable_snd (α := W))).aemeasurable (μ := M.joint ν)
    obtain ⟨good, hgood, ho⟩ := h.overlap
    have ht := hgood.and (M.ae_fst hr)
    refine factors_of_resample hZ (hm.comp measurable_fst).aemeasurable ?_
    filter_upwards [ht, ae_resample hZ ht, ae_same_label hZ] with x hx hy he
    filter_upwards [hy, he] with y hy' he'
    exact readout_eq_of_overlap (ho y x hy'.1 hx.1 he') hy'.2 hx.2
  · rintro ⟨f, hf, he⟩
    exact ⟨f ∘ Z, hf.comp h.1, Measure.ae_ae_of_ae_compProd he.symm⟩

theorem Separates.learns_iff (h : M.Separates ν Z A) (hm : Measurable g) (hg : Integrable g ν) :
    M.Learns ν g ↔ Factors (M.joint ν) (Z ∘ Prod.snd) (g ∘ Prod.fst) :=
  (M.learns_iff_reveals hm hg).trans (h.reveals_iff hm)

end Rati.SLT.BinaryEvidence.HistoryModel
