/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.FinitePosteriorSupport
import RatiSLTExamples.DiffuseReward
import RatiSLTExamples.PowerPosteriorSupport

/-! # Residual uncertainty under a saturating discount

Above the quarter-power threshold and through one half, the posterior
has the measure class of the prior conditioned on the reward-amplitude
product. Above one half it has the measure class of the original prior.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open BinaryEvidence.HistoryModel ProbabilityTheory Rati.Learning.ConditionalExperiment
open scoped ENNReal Topology

variable {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] {α : ℝ}
    {u : ℝ × ℝ → ℝ}

private theorem equivalent_of_same (ha : 0 < α) {w z : ℝ × ℝ}
    (h : sameObservables α w.1 w.2 z.1 z.2) :
    ae ((model α).stream w) = ae ((model α).stream z) := by
  rw [model_stream, model_stream]
  exact le_antisymm ((power_ac ha).mpr h).ae_le
    ((power_ac ha).mpr ⟨fun h' => (h.1 h').symm, fun h' => (h.2 h').symm⟩).ae_le

theorem residual_coefficients (ha : α ∈ Ioc (0 : ℝ) (1 / 4)) :
    (model α).SameNullSets ν coefficients :=
  (reveals_coefficients ha).sameNullSets measurable_coefficients
    (p := fun _ => True) (.of_forall fun _ => trivial) fun _ _ _ _ he =>
      equivalent_of_same ha.1
        ⟨fun _ => congrArg Prod.fst he, fun _ => congrArg Prod.snd he⟩

theorem residual_product (ha : α ∈ Ioc (1 / 4 : ℝ) (1 / 2)) :
    (model α).SameNullSets ν leading :=
  (identifies_leading ha).1.sameNullSets measurable_leading
    (p := fun _ => True) (.of_forall fun _ => trivial) fun _ _ _ _ he =>
      equivalent_of_same (lt_trans (by norm_num) ha.1)
        ⟨fun _ => he, fun h => (ha.1.not_ge h).elim⟩

theorem residual_prior (ha : 1 / 2 < α) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂(model α).stream w,
      ae ((model α).fullLaw ν id s : Measure (ℝ × ℝ)) = ae ν := by
  let M := model α
  have h : ∀ᵐ w ∂ν, ∀ᵐ z ∂ν, ae (M.kernel w) = ae (M.kernel z) :=
    .of_forall fun _ => .of_forall fun _ => equivalent_of_same (lt_trans (by norm_num) ha)
      ⟨fun h => (ha.not_ge h).elim, fun h => (ha.not_ge (h.trans (by norm_num))).elim⟩
  have he := posterior_ae_of_equivalence h
  exact Measure.ae_ae_of_ae_compProd
    (p := fun p => ae (M.fullLaw ν id p.2 : Measure (ℝ × ℝ)) = ae ν)
    (ae_of_ae_map measurable_snd.aemeasurable he)

theorem reward_event_limit (ha : α ∈ Ioc (1 / 4 : ℝ) (1 / 2)) {A : Set ℝ}
    (hA : MeasurableSet A) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂(model α).stream w,
      Tendsto (fun n => ((model α).pathLaw ν Prod.fst n s : Measure ℝ).real A) atTop (𝓝 0) ↔
        condDistrib Prod.fst leading ν (leading w) A = 0 :=
  (residual_product ha).event_vanishes measurable_leading.aemeasurable measurable_fst hA

omit [IsProbabilityMeasure ν] in
theorem leading_density (hd : ν ≪ volume) : ν.map leading ≪ volume := by
  have h := productReward_density hd
  rw [Measure.volume_eq_prod ℝ ℝ] at h
  have he := (h.map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous
  rw [Measure.map_map measurable_fst measurable_productReward] at he
  exact he

omit [IsProbabilityMeasure ν] in
theorem productAmplitude_density (hd : ν ≪ volume) :
    ν.map (fun w => (leading w, w.2)) ≪ volume := by
  have hs := hd.map measurable_swap
  rw [Measure.volume_eq_prod ℝ ℝ, Measure.prod_swap] at hs
  have h := productReward_density (ν := ν.map Prod.swap) hs
  rw [Measure.map_map measurable_productReward measurable_swap] at h
  rwa [show productReward ∘ Prod.swap = (fun w => (leading w, w.2)) by
    funext w; simp [productReward, leading, mul_comm]] at h


/-- Both marginal limiting posteriors have densities beyond the
quarter-power threshold. This holds even on the half-power boundary. -/
theorem marginal_densities (ha : 1 / 4 < α) (hd : ν ≪ volume) :
    ∀ᵐ w ∂ν, ∀ᵐ s ∂(model α).stream w,
      ((model α).fullLaw ν Prod.fst s : Measure ℝ) ≪ volume ∧
      ((model α).fullLaw ν Prod.snd s : Measure ℝ) ≪ volume := by
  by_cases hu : α ≤ 1 / 2
  · have h := residual_product (ν := ν) ⟨ha, hu⟩
    have hx := productReward_density hd
    have hy := productAmplitude_density hd
    rw [Measure.volume_eq_prod ℝ ℝ] at hx hy
    filter_upwards [h.density measurable_leading measurable_fst hx,
      h.density measurable_leading measurable_snd hy] with w hw hw'
    exact hw.and hw'
  let M := model α
  filter_upwards [residual_prior (ν := ν) (lt_of_not_ge hu), M.fullLaw_map ν measurable_fst,
    M.fullLaw_map ν measurable_snd] with w hw hx hy
  filter_upwards [hw, hx, hy] with s hs hsx hsy
  have h := (Measure.ae_le_iff_absolutelyContinuous.mp hs.le).trans hd
  rw [Measure.volume_eq_prod ℝ ℝ] at h
  rw [hsx, hsy]
  exact ⟨(h.map measurable_fst).trans Measure.quasiMeasurePreserving_fst.absolutelyContinuous,
    (h.map measurable_snd).trans Measure.quasiMeasurePreserving_snd.absolutelyContinuous⟩

omit [IsProbabilityMeasure ν] in
theorem product_atomless (hd : ν ≪ volume) : NullSingletonClass (ν.map leading) :=
  ⟨fun t => leading_density hd (measure_singleton t)⟩

/-- Conditional on the product, even prior knowledge of that product
does not change the weak limit of the joint parameter posterior.
At any finite time, the two posteriors are mutually singular. -/
theorem oracle_product (ha : α ∈ Ioc (0 : ℝ) (1 / 2)) (hd : ν ≪ volume) :
    let M := model α
    ∀ᵐ p ∂ν.map leading, let C := condDistrib id leading ν p
      ∀ᵐ w ∂C, ∀ᵐ s ∂M.stream w,
        (∀ n, (M.pathLaw ν id n s : Measure (ℝ × ℝ)) ⟂ₘ M.pathLaw C id n s) ∧
        Tendsto (fun n => M.pathLaw ν id n s) atTop (𝓝 (M.fullLaw ν id s)) ∧
        Tendsto (fun n => M.pathLaw C id n s) atTop (𝓝 (M.fullLaw ν id s)) := by
  let _ := product_atomless hd
  let M := model α
  filter_upwards [M.oracle_singular (ν := ν) measurable_leading,
    (reveals_leading (ν := ν) ha).oracle_limit measurable_leading measurable_id] with p hp hp'
  filter_upwards [hp, hp'] with w hw hw'
  exact hw.and hw'

end Rati.SLT.DiscountProbe.Saturating
