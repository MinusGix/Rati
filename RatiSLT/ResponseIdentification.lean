/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.ResponseHistory

/-! # Posterior identification under arbitrary vanishing feedback

Separating two singular response laws requires only a rational interval
test on the first derivative where they differ. In particular the random
pattern of visible orders can depend on the actions.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

open BinaryEvidence.HistoryModel

variable {W : Type*} [MeasurableSpace W] {ν : Measure W} {H : ProbePlan}
    {r : W → ℝ → ℝ} {f g : ℝ → ℝ} {n k : ℕ} {s : Stream}

/-- The first differing order is visible almost surely whenever the two
laws are singular. -/
theorem singular_visible_difference
    (hd : ∀ᵐ s ∂(H.readout f).actionLaw 1, Tendsto (H.inputs coord s) atTop (𝓝 0))
    (hf : AnalyticAt ℝ f 0) (hg : AnalyticAt ℝ g 0)
    (hs : (H.readout f).actionLaw 1 ⟂ₘ (H.readout g).actionLaw 1) :
    ∃ k : ℕ, iteratedDeriv k f 0 ≠ iteratedDeriv k g 0 ∧
      ∀ᵐ s ∂(H.readout f).actionLaw 1, visible (H.inputs coord s) k := by
  classical
  have h := (readout_singular_iff hd hf hg).mp hs
  have hn : ∃ k : ℕ, iteratedDeriv k f 0 ≠ iteratedDeriv k g 0 := by
    obtain ⟨s, hs⟩ := h.exists
    by_contra! he
    exact hs fun k _ => he k
  refine ⟨Nat.find hn, Nat.find_spec hn, ?_⟩
  filter_upwards [h, hd] with s hs hd'
  by_contra he
  apply hs
  intro k hk
  by_contra hk'
  exact he (hk.lower hd' (Nat.find_min' hn hk'))

def derivativeTest (i : ℕ × ℚ × ℚ) : Set VisibleData :=
  {t | (t i.1).1 = true ∧ (t i.1).2 ∈ Ioo (i.2.1 : ℝ) (i.2.2 : ℝ)}

theorem measurable_derivativeTest (i : ℕ × ℚ × ℚ) : MeasurableSet (derivativeTest i) :=
  (measurableSet_eq_fun (measurable_pi_apply i.1).fst measurable_const).inter
    ((measurable_pi_apply i.1).snd measurableSet_Ioo)

theorem derivativeTest_iff {i : ℕ × ℚ × ℚ} {V : ℕ → Prop} :
    derivativeData V f ∈ derivativeTest i ↔
      V i.1 ∧ iteratedDeriv i.1 f 0 ∈ Ioo (i.2.1 : ℝ) (i.2.2 : ℝ) := by
  by_cases h : V i.1 <;> simp [derivativeData, derivativeTest, h]

private theorem rational_interval {x y : ℝ} (h : x ≠ y) :
    ∃ a b : ℚ, x ∈ Ioo (a : ℝ) (b : ℝ) ∧ y ∉ Ioo (a : ℝ) (b : ℝ) := by
  rcases lt_or_gt_of_ne h with hxy | hyx
  · obtain ⟨a, ha⟩ := exists_rat_lt x
    obtain ⟨b, hb, hb'⟩ := exists_rat_btwn hxy
    exact ⟨a, b, ⟨ha, hb⟩, fun h => hb'.not_ge h.2.le⟩
  · obtain ⟨a, ha, ha'⟩ := exists_rat_btwn hyx
    obtain ⟨b, hb⟩ := exists_rat_gt x
    exact ⟨a, b, ⟨ha', hb⟩, fun h => ha.not_ge h.1.le⟩

theorem separates_responses (hr : ∀ d, Measurable fun w => r w d)
    (ha : ∀ᵐ w ∂ν, AnalyticAt ℝ (r w) 0)
    (hd : ∀ᵐ w ∂ν, ∀ᵐ s ∂(H.readout (r w)).actionLaw 1,
      Tendsto (H.inputs coord s) atTop (𝓝 0)) :
    (H.responseModel r hr).Separates ν H.observedData derivativeTest := by
  refine ⟨H.measurable_observedData, measurable_derivativeTest, _, ha.and hd, ?_⟩
  intro w z hw hz hs
  obtain ⟨k, hk, hv⟩ := singular_visible_difference hw.2 hw.1 hz.1 hs
  obtain ⟨a, b, hab, hab'⟩ := rational_interval hk
  refine ⟨(k, a, b), ?_, ?_⟩
  · rw [response_stream]
    filter_upwards [H.observedData_eq hw.1, hw.2, hv] with s he hd' h
    rw [he hd', derivativeTest_iff]
    exact ⟨h, hab⟩
  · rw [response_stream]
    filter_upwards [H.observedData_eq hz.1, hz.2] with s he hd'
    rw [he hd', derivativeTest_iff]
    exact fun h => hab' h.2


variable [StandardBorelSpace W] [IsProbabilityMeasure ν] {u : W → ℝ}

/-- For arbitrary adaptive plans the list of reported derivatives is
random. A *single* decoding function must work across all histories. -/
theorem response_learns_iff (hr : ∀ d, Measurable fun w => r w d)
    (ha : ∀ᵐ w ∂ν, AnalyticAt ℝ (r w) 0)
    (hd : ∀ᵐ w ∂ν, ∀ᵐ s ∂(H.readout (r w)).actionLaw 1,
      Tendsto (H.inputs coord s) atTop (𝓝 0))
    (hm : Measurable u) (hu : Integrable u ν) :
    (H.responseModel r hr).Learns ν u ↔
      ∃ b : VisibleData → ℝ, Measurable b ∧ ∀ᵐ w ∂ν, ∀ᵐ s ∂(H.readout (r w)).actionLaw 1,
        u w = b (derivativeData (visible (H.inputs coord s)) (r w)) := by
  constructor
  · intro h
    obtain ⟨b, hb, he⟩ := ((separates_responses hr ha hd).learns_iff hm hu).mp h
    have he' : ∀ᵐ w ∂ν, ∀ᵐ s ∂(H.readout (r w)).actionLaw 1, u w = b (H.observedData s) :=
      Measure.ae_ae_of_ae_compProd he
    refine ⟨b, hb, ?_⟩
    filter_upwards [he', ha, hd] with w hw ha' hd'
    filter_upwards [hw, H.observedData_eq ha', hd'] with s hs hs' hs''
    exact hs.trans (congrArg b (hs' hs''))
  · rintro ⟨b, hb, he⟩
    apply (learns_iff_reveals _ hm hu).mpr
    refine ⟨b ∘ H.observedData, hb.comp H.measurable_observedData, ?_⟩
    filter_upwards [he, ha, hd] with w hw ha' hd'
    rw [response_stream]
    filter_upwards [hw, H.observedData_eq ha', hd'] with s hs hs' hs''
    exact (congrArg b (hs' hs'')).trans hs.symm

/-- If the visible orders are deterministic at each truth, their common
data give a label on the parameter space itself. -/
theorem response_identifies (hr : ∀ d, Measurable fun w => r w d)
    (ha : ∀ᵐ w ∂ν, AnalyticAt ℝ (r w) 0)
    (hd : ∀ᵐ w ∂ν, ∀ᵐ s ∂(H.readout (r w)).actionLaw 1,
      Tendsto (H.inputs coord s) atTop (𝓝 0))
    {V : W → ℕ → Prop}
    (hv : ∀ᵐ w ∂ν, ∀ᵐ s ∂(H.readout (r w)).actionLaw 1,
      ∀ k, visible (H.inputs coord s) k ↔ V w k) :
    (H.responseModel r hr).Identifies ν (fun w => derivativeData (V w) (r w)) := by
  let _ : Nonempty W := ⟨ha.exists.choose⟩
  have h : (H.responseModel r hr).Reveals ν (fun w => derivativeData (V w) (r w)) := by
    refine ⟨H.observedData, H.measurable_observedData, ?_⟩
    filter_upwards [ha, hd, hv] with w ha' hd' hv'
    rw [response_stream]
    filter_upwards [H.observedData_eq ha', hd', hv'] with s he hs hk
    rw [he hs, show visible (H.inputs coord s) = V w from funext fun k => propext (hk k)]
  refine h.identifies_on ((ha.and hd).and hv) ?_
  intro w z hw hz he hs
  obtain ⟨k, hk, hvw⟩ := singular_visible_difference hw.1.2 hw.1.1 hz.1.1 hs
  obtain ⟨s, hw', hs'⟩ := (hw.2.and hvw).exists
  have hk' := (hw' k).mp hs'
  have he' := congrFun he k
  by_cases hkz : V z k
  · exact hk (by simpa only [derivativeData, ite_eq_left hk', ite_eq_left hkz]
      using congrArg Prod.snd he')
  · simp [derivativeData, hk', hkz] at he'

end Rati.SLT.DiscountProbe.ProbePlan
