/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PriorContamination
import RatiSLTExamples.PrescribedRadii
import RatiSLTExamples.DecisionCounts

/-! # Exceptional signals under arbitrarily small changes to a diffuse prior

One prior works for all power schedules. The sampling law and
almost-sure qualification refer to each fixed signal and schedule.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open Rati.Learning SingularLearningTheory MeasureTheory Set Filter BinaryEvidence
open scoped ENNReal Topology

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {l r s u v : ℝ}
  {n i j : ℕ} {ω : Ω}
variable {d : ℕ → ℝ} {z : ℝ}
open Rati.Learning.Occupation Real ProbabilityTheory
open ProductModel ProductModel.Edge ScaleIdentity
variable {μ ν : Measure ℝ} {f g : ℝ → ℝ} {p c : ℝ}
variable {a x : ℝ}
variable {b : ℝ}
variable {S : Set ℝ}
variable {t ε : ℝ}
variable {α : ℝ}

theorem realizable_iff (hr : r ∈ Icc (0 : ℝ) 1) :
    (∃ μ : Measure ℝ, IsProbabilityMeasure μ ∧ μ ProductModel.unitInterval = 1 ∧
      priorRadius μ = r ∧ unstableRadii μ = S) ↔ S.Countable ∧ S ⊆ Ioo (0 : ℝ) r := by
  constructor
  · rintro ⟨μ, hm, _, rfl, rfl⟩
    exact ⟨unstable_countable μ, unstable_subset μ⟩
  exact fun ⟨hc, hs⟩ => prescribe_radii hr hc hs

theorem prescribe_near [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : μ ProductModel.unitInterval = 1) (hc : S.Countable) (hs : S ⊆ Ioo (0 : ℝ) 1)
    (he : 0 < ε) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ProductModel.unitInterval = 1 ∧
      priorRadius ν = 1 ∧ unstableRadii ν = S ∧
      (∀ A, |ν.real A - μ.real A| < ε) ∧ μ.support ⊆ ν.support ∧
      ν.support ⊆ ProductModel.unitInterval := by
  obtain ⟨ρ, hi, hm, hr, hρ⟩ := prescribe_radii (right_mem_Icc.mpr zero_le_one) hc hs
  obtain ⟨t, ht, ht'⟩ := exists_between (lt_min he zero_lt_one)
  obtain ⟨hl, hu⟩ := lt_min_iff.mp ht'
  have ho : t ∈ Ioo (0 : ℝ) 1 := ⟨ht, hu⟩
  have hh := Ioo_subset_Icc_self ho
  have hp := contaminate_probability hh μ ρ
  have hv := contaminate_one hh hμ hm
  have hc := (priorRadius_mem (hμ.trans_ne one_ne_zero)).2.trans_eq hr.symm
  refine ⟨_, hp, hv, ?_, ?_, fun A => (contaminate_distance hh μ ρ A).trans_lt hl, ?_, ?_⟩
  · rw [contaminate_radius ho (hμ.trans_ne one_ne_zero) (hm.trans_ne one_ne_zero),
      max_eq_right hc, hr]
  · rw [contaminate_diffuse ho (hμ.trans_ne one_ne_zero) (hm.trans_ne one_ne_zero) hc, hρ]
  · rw [contaminate_support ho]
    exact subset_union_left
  exact Measure.support_subset_of_isClosed isClosed_Icc
    ((mem_ae_iff_prob_eq_one measurableSet_Icc).mpr hv)

theorem power_growing_iff (α : ℝ) (X : ℕ → Ω → Bool) (ω : Ω) :
    (powerPlan α).Growing X ω ↔ α ≤ 1 / 2 := by
  refine ⟨fun hh => ?_, fun ha => power_grows ha X ω⟩
  apply (cumulative_decay_diverges_iff α).mp
  refine (tendsto_atTop_add_const_left _ (-2) hh).congr fun n => ?_
  rw [power_time]
  ring

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem power_unsettled (ha : 0 ≤ α) (hu : |u| ≤ 1)
    (hx : Follows P (powerPlan α) u X) :
    ∀ᵐ ω ∂P, ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ ProductModel.unitInterval ≠ 0 →
      ((¬∃ c, Tendsto ((powerPlan α).latentLoss X ω μ) atTop (𝓝 c)) ↔
        α ≤ 1 / 2 ∧ |u| ∈ unstableRadii μ) := by
  filter_upwards [hx.ae_cost_exception (power_bounded ha) hu] with ω h μ hi hm
  rw [h μ hi hm, power_growing_iff]

/-- In particular, a single arbitrarily close prior can give persistent
oscillation exactly at the interior, nonzero rational magnitudes when
the cumulative information diverges. -/
theorem rational_exceptions [IsProbabilityMeasure μ] [NullSingletonClass μ]
    (hμ : μ ProductModel.unitInterval = 1) (he : 0 < ε) :
    ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧ ν ProductModel.unitInterval = 1 ∧
      (∀ A, |ν.real A - μ.real A| ≤ ε / 2) ∧
      (μ.support = ProductModel.unitInterval → ν.support = μ.support) ∧
      ∀ α : ℝ, 0 ≤ α → ∀ u : ℝ, |u| ≤ 1 → ∀ (P : Measure Ω), IsProbabilityMeasure P →
        ∀ X, Follows P (powerPlan α) u X → ∀ᵐ ω ∂P,
          (¬∃ c, Tendsto ((powerPlan α).latentLoss X ω ν) atTop (𝓝 c)) ↔
            α ≤ 1 / 2 ∧ |u| ∈ Ioo (0 : ℝ) 1 ∧ ∃ q : ℚ, (q : ℝ) = |u| := by
  let S := Ioo (0 : ℝ) 1 ∩ range (fun q : ℚ => (q : ℝ))
  have hc : S.Countable := (countable_range _).mono inter_subset_right
  obtain ⟨ν, hi, hm, _, hs, hd, hl, hu⟩ :=
    prescribe_near hμ hc inter_subset_left (half_pos he)
  refine ⟨ν, hi, hm, fun A => (hd A).le, fun h => hl.antisymm' (hu.trans h.ge),
    fun α ha u hv P hP X hx => ?_⟩
  filter_upwards [power_unsettled ha hv hx] with ω h
  rw [h ν inferInstance (hm.trans_ne one_ne_zero), hs]
  rfl

end Rati.SLT.DiscountProbe.ProbePlan
