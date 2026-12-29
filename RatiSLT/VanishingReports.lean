/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.SmallReports
import RatiSLT.PosteriorMeasureClass

/-! # No shrinking report can locate a continuously uncertain target

The rule may inspect even the infinite stream. Both the locations
and the sizes of the reported sets can depend on the observed actions.
-/

noncomputable section
namespace Rati.SLT.BinaryEvidence.HistoryModel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology ProbabilityTheory

variable {W : Type*} [MeasurableSpace W] (M : HistoryModel W)
    {ν : Measure W} [IsProbabilityMeasure ν] {T : Type*} [MeasurableSpace T]
    [StandardBorelSpace T] [Nonempty T] {g : W → T}
open Rati.Learning.SmallReports

theorem joint_density (hg : Measurable g) {ρ : Measure T} [SFinite ρ]
    (hd : ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, (M.fullLaw ν g s : Measure T) ≪ ρ) :
    (M.joint ν).map (fun p => (p.2, g p.1)) ≪ ((M.joint ν).map Prod.snd).prod ρ := by
  let B := condDistrib (g ∘ Prod.fst) Prod.snd (M.joint ν)
  obtain ⟨ρ', hρ', h₁, h₂⟩ := exists_isFiniteMeasure_absolutelyContinuous ρ
  have hm : MeasurableSet {s | B s ≪ ρ'} :=
    Kernel.measurableSet_absolutelyContinuous B (Kernel.const Stream ρ')
  have ht : ∀ᵐ s ∂(M.joint ν).map Prod.snd, B s ≪ ρ' := by
    rw [ae_map_iff measurable_snd.aemeasurable hm]
    refine Measure.ae_compProd_of_ae_ae (measurable_snd hm) ?_
    exact hd.mono fun _ hw => hw.mono fun _ hs => hs.trans h₁
  have he : (M.joint ν).map (fun p => (p.2, g p.1)) = (M.joint ν).map Prod.snd ⊗ₘ B :=
    (compProd_map_condDistrib measurable_snd.aemeasurable
      (hg.comp measurable_fst).aemeasurable).symm
  rw [he, ← Measure.compProd_const]
  exact Measure.AbsolutelyContinuous.compProd_right (ht.mono fun _ h => h.trans h₂)

theorem small_report_limit (hg : Measurable g) {ρ : Measure T} [SFinite ρ]
    (hd : ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, (M.fullLaw ν g s : Measure T) ≪ ρ)
    {A : ℕ → Set (Stream × T)} (hm : ∀ n, MeasurableSet (A n))
    (ht : Tendsto (fun n => ∫⁻ s, ρ (Prod.mk s ⁻¹' A n) ∂(M.joint ν).map Prod.snd)
      atTop (𝓝 0)) :
    Tendsto (fun n => M.joint ν {p | (p.2, g p.1) ∈ A n}) atTop (𝓝 0) :=
  vanishing_coverage measurable_snd (hg.comp measurable_fst) (M.joint_density hg hd) hm ht

variable {u : W → ℝ}

theorem radius_limit (hu : Measurable u)
    (hd : ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, (M.fullLaw ν u s : Measure ℝ) ≪ volume)
    {f : ℕ → Stream → ℝ} (hf : ∀ n, Measurable (f n))
    {r : ℕ → ℝ} (hr : Tendsto r atTop (𝓝 0)) :
    Tendsto (fun n => M.joint ν {p | |u p.1 - f n p.2| ≤ r n}) atTop (𝓝 0) :=
  vanishing_radius measurable_snd (hu.comp measurable_fst) (M.joint_density hu hd) hf hr

theorem no_guess (hu : Measurable u)
    (hd : ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, (M.fullLaw ν u s : Measure ℝ) ≪ volume)
    {f : Stream → ℝ} (hf : Measurable f) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, f s ≠ u w := by
  have h := M.radius_limit hu hd (f := fun _ => f) (fun _ => hf)
    (r := fun _ => 0) tendsto_const_nhds
  have he := tendsto_nhds_unique tendsto_const_nhds h
  apply Measure.ae_ae_of_ae_compProd (κ := M.kernel) (μ := ν) (p := fun p => f p.2 ≠ u p.1)
  simpa only [joint, ae_iff, ne_eq, not_not, abs_nonpos_iff, sub_eq_zero, eq_comm] using he

theorem no_estimator (hu : Measurable u)
    (hd : ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w, (M.fullLaw ν u s : Measure ℝ) ≪ volume)
    (f : (n : ℕ) → Row n → ℝ) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂M.stream w,
      ¬ Tendsto (fun n => f n (history coord n s)) atTop (𝓝 (u w)) := by
  have hm : Measurable (fun s => limsup (fun n => f n (history coord n s)) atTop) :=
    Measurable.limsup fun n => (measurable_of_finite (f n)).comp
      (continuous_history n).measurable
  exact (M.no_guess hu hd hm).mono fun _ hw => hw.mono fun _ hs ht => hs ht.limsup_eq

end Rati.SLT.BinaryEvidence.HistoryModel
