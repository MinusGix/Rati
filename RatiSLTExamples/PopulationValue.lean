/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLTExamples.PopulationReward

/-! # Decision value for every measurable reward question

Separation by finite records implies a strict improvement for every
unresolved score determined by the coefficients, including arbitrary
events and nonmonotone functions. The constant-label case gives a
strict gain over the prior with fast decay.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.Saturating
open Rati.Learning ProbeResponse MeasureTheory Set Filter BinaryEvidence ProbePlan
open BinaryEvidence.HistoryModel ProbabilityTheory
open scoped ENNReal Topology

variable {ν : Measure (ℝ × ℝ)} [IsProbabilityMeasure ν] {α : ℝ}
    {u : ℝ × ℝ → ℝ}
open LawFamily

variable {T : Type*} [MeasurableSpace T] {L : ℝ × ℝ → T}

omit [IsProbabilityMeasure ν] in
theorem factors_of_nonzero (hp : ∀ᵐ w ∂ν, leading w ≠ 0) (hm : Measurable u) :
    Factors ν coefficients u :=
  ⟨u ∘ representative, hm.comp measurable_representative,
    hp.mono fun _ hw => congrArg u (representative_pair hw).symm⟩

omit [IsProbabilityMeasure ν] in
theorem factors_reward (hy : ∀ᵐ w ∂ν, w.2 ≠ 0) {f : ℝ → ℝ} (hf : Measurable f) :
    Factors ν coefficients (f ∘ Prod.fst) :=
  ⟨f ∘ Prod.fst ∘ representative, hf.comp (measurable_fst.comp measurable_representative),
    hy.mono fun _ hw => congrArg f (representative_reward hw).symm⟩

/-- The sharp criterion also covers tasks that vary inside the
zero-product class. Only the conditional mean there can matter. -/
theorem BoundedResponse.same_value (h : BoundedResponse ν) (ha : 0 < α)
    (hu : UnitCost ν u) (hL : Measurable L) (hr : (model α).Reveals ν L)
    (hl : Factors ν coefficients L) :
    (model α).fullRisk ν u = labelRisk ν L u ↔
      labelMean ν coefficients u =ᵐ[ν] labelMean ν L u := by
  obtain ⟨_, hK, hs⟩ := h.compact
  exact (model_factors α ν).risk_eq_iff hr hL hu measurable_coefficients hK hs
    (h.separates ha) hl

theorem BoundedResponse.informative (h : BoundedResponse ν) (ha : 0 < α)
    (hu : UnitCost ν u) (hL : Measurable L) (hr : (model α).Identifies ν L)
    (hl : Factors ν coefficients L) (hf : Factors ν coefficients u) :
    (0 < (model α).fullRisk ν u ∧ (model α).fullRisk ν u < labelRisk ν L u) ↔
      ¬ Factors ν L u := by
  obtain ⟨_, hK, hs⟩ := h.compact
  rw [(model α).fullRisk_pos hu, hr.reveals_iff,
    (model α).strict_of_separation hr.1 hL hu measurable_coefficients hK hs
      (h.separates ha) hl hf, and_self]

theorem BoundedResponse.middle (h : BoundedResponse ν) (ha : α ∈ Ioc (1 / 4 : ℝ) (1 / 2))
    (hu : UnitCost ν u) (hf : Factors ν coefficients u) :
    (0 < (model α).fullRisk ν u ∧ (model α).fullRisk ν u < labelRisk ν leading u) ↔
      ¬ Factors ν leading u :=
  h.informative (lt_trans (by norm_num) ha.1) hu measurable_leading (identifies_leading ha)
    ⟨Prod.fst, measurable_fst, .rfl⟩ hf

theorem BoundedResponse.fast (h : BoundedResponse ν) (ha : 1 / 2 < α)
    (hu : UnitCost ν u) (hf : Factors ν coefficients u) :
    (0 < (model α).fullRisk ν u ∧
      (model α).fullRisk ν u < labelRisk ν (fun _ => (0 : ℝ)) u) ↔
        ¬ ∃ c, ∀ᵐ w ∂ν, u w = c := by
  rw [← factors_const_iff (0 : ℝ)]
  exact h.informative (lt_trans (by norm_num) ha) hu measurable_const (identifies_constant ha)
    ⟨fun _ => 0, measurable_const, .rfl⟩ hf

/-- Away from the axes, every nonconstant task benefits from some
finite number of actions. The required length can depend on the task. -/
theorem every_task (h : BoundedResponse ν) (ha : 1 / 2 < α)
    (hp : ∀ᵐ w ∂ν, leading w ≠ 0) (hu : UnitCost ν u)
    (hn : ¬ ∃ c, ∀ᵐ w ∂ν, u w = c) :
    0 < (model α).fullRisk ν u ∧ ∀ᶠ n in atTop,
      ((model α).rows n).bayesLoss ν u < labelRisk ν (fun _ => (0 : ℝ)) u := by
  obtain ⟨h₁, h₂⟩ := (h.fast ha hu (factors_of_nonzero hp hu.measurable)).mpr hn
  exact ⟨h₁, ((model α).bayesLoss_limit hu).eventually (gt_mem_nhds h₂)⟩

/-- Even with mass on reward zero, this applies to every nonconstant
measurable reward question if amplitude is positive. -/
theorem every_reward_event (h : BoundedResponse ν) (ha : 1 / 2 < α)
    (hy : ∀ᵐ w ∂ν, w.2 ≠ 0) {A : Set ℝ} (hA : MeasurableSet A) :
    let g := (A.indicator (1 : ℝ → ℝ)) ∘ (Prod.fst : ℝ × ℝ → ℝ)
    (0 < (model α).fullRisk ν g ∧
      (model α).fullRisk ν g < labelRisk ν (fun _ => (0 : ℝ)) g) ↔
        ¬ ∃ c, ∀ᵐ w ∂ν, g w = c := by
  let f := A.indicator (1 : ℝ → ℝ)
  have hf : Measurable f := measurable_const.indicator hA
  apply h.fast ha _ (factors_reward hy hf)
  refine ⟨hf.comp measurable_fst, .of_forall fun w => ?_⟩
  by_cases hw : w.1 ∈ A <;> simp [f, hw]

end Rati.SLT.DiscountProbe.Saturating
