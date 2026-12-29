/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CostLimits

/-! # Countably many exceptional signal magnitudes per prior

Only a positive atom strictly below the largest supported magnitude
can keep the posterior square cost oscillating. The exceptional set
can be identified without specifying the probing strategy.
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

def unstableRadii (μ : Measure ℝ) : Set ℝ :=
  {r | 0 < r ∧ r < priorRadius μ ∧ μ (edge r ∩ ProductModel.unitInterval) ≠ 0}

theorem unstable_subset (μ : Measure ℝ) :
    unstableRadii μ ⊆ Ioo (0 : ℝ) (priorRadius μ) :=
  fun _ h => ⟨h.1, h.2.1⟩

theorem unstable_countable (μ : Measure ℝ) [IsFiniteMeasure μ] :
    (unstableRadii μ).Countable := by
  have hc := Measure.countable_meas_level_set_pos (μ := μ) continuous_abs.measurable
  exact hc.mono fun r hr => (pos_iff_ne_zero.mpr hr.2.2).trans_le
    (measure_mono inter_subset_left)

theorem unstable_signals (μ : Measure ℝ) [IsFiniteMeasure μ] :
    {u : ℝ | |u| ∈ unstableRadii μ}.Countable := by
  have hc := unstable_countable μ
  refine (hc.union (hc.preimage neg_injective)).mono fun u hu => ?_
  change |u| ∈ unstableRadii μ at hu
  rcases le_total 0 u with h | h
  · exact Or.inl (by rwa [abs_of_nonneg h] at hu)
  exact Or.inr (by rwa [abs_of_nonpos h] at hu)

theorem edge_null (μ : Measure ℝ) [NullSingletonClass μ] (r : ℝ) :
    μ (edge r ∩ ProductModel.unitInterval) = 0 := by
  refine measure_mono_null ?_ ((countable_singleton r).insert (-r) |>.measure_zero μ)
  rintro x ⟨hx, _⟩
  change |x| = r at hx
  rcases le_total x 0 with h | h
  · left
    rw [abs_of_nonpos h] at hx
    linarith only [hx]
  exact Or.inr (by rwa [abs_of_nonneg h] at hx)

theorem unstable_empty (μ : Measure ℝ) [NullSingletonClass μ] : unstableRadii μ = ∅ :=
  eq_empty_iff_forall_notMem.mpr fun r hr => hr.2.2 (edge_null μ r)

variable [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem Follows.ae_cost_exception (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1) :
    ∀ᵐ ω ∂P, ∀ μ : Measure ℝ, IsFiniteMeasure μ → μ ProductModel.unitInterval ≠ 0 →
      ((¬∃ c, Tendsto (H.latentLoss X ω μ) atTop (𝓝 c)) ↔
        H.Growing X ω ∧ |u| ∈ unstableRadii μ) := by
  filter_upwards [hx.ae_cost_unsettled hb hu] with ω he μ hm hμ
  rw [he μ hm hμ]
  simp only [unstableRadii, mem_ofPred_eq, abs_pos, lt_priorRadius hμ]

theorem Follows.ae_cost_regular (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1)
    [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0) (hr : |u| ∉ unstableRadii μ) :
    ∀ᵐ ω ∂P, ∃ c, Tendsto (H.latentLoss X ω μ) atTop (𝓝 c) := by
  filter_upwards [hx.ae_cost_exception hb hu] with ω hh
  exact Classical.byContradiction fun hn => hr ((hh _ inferInstance hμ).mp hn).2

/-- For a fixed prior and any diffuse distribution of true signals,
the convergence statement holds for almost every admissible signal. -/
theorem diffuse_signals (ν : Measure ℝ) [NullSingletonClass ν]
    [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0) :
    ∀ᵐ u ∂ν, |u| ≤ 1 → ∀ (H : ProbePlan) (X : ℕ → Ω → Bool), H.Bounded →
      Follows P H u X → ∀ᵐ ω ∂P, ∃ c, Tendsto (H.latentLoss X ω μ) atTop (𝓝 c) := by
  filter_upwards [(unstable_signals μ).ae_notMem ν] with u hu hb H X h hx
  exact hx.ae_cost_regular h hb hμ hu

end Rati.SLT.DiscountProbe.ProbePlan
