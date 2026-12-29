/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionGap
import RatiSLT.HistoryIdentification

/-! # A decision gap gives eventual disagreement

Every price between the two bounds separates both learners on
the entire tail of a growing experiment. The bounds are uniform
over the price interval. The eventual time may depend on the signal
and the realized history.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}
variable {Ω : Type*} {H : ProbePlan} {X : ℕ → Ω → Bool} {ω : Ω}

variable [IsFiniteMeasure μ] (hm : μ ProductModel.unitInterval ≠ 0)
include hm

theorem eventually_cost_lt (hc : costProfile μ |u| 0 < c)
    (hh : ∀ y, MapClusterPt y atTop (H.latentLoss X ω μ) ↔ y ∈ limitingCosts μ u) :
    ∀ᶠ n in atTop, H.latentLoss X ω μ n < c := by
  rw [← (cost_extrema hm hh).2] at hc
  exact eventually_lt_of_limsup_lt hc (isBoundedUnder_of_eventually_le
    (Eventually.of_forall fun n => (latentLoss_range hm _ _ _ n).2))

theorem eventually_lt_cost (hc : c < costProfile μ |u| 1)
    (hh : ∀ y, MapClusterPt y atTop (H.latentLoss X ω μ) ↔ y ∈ limitingCosts μ u) :
    ∀ᶠ n in atTop, c < H.latentLoss X ω μ n := by
  rw [← (cost_extrema hm hh).1] at hc
  exact eventually_lt_of_lt_liminf hc (isBoundedUnder_of_eventually_ge
    (Eventually.of_forall fun n => (latentLoss_range hm _ _ _ n).1))

variable [IsFiniteMeasure ν] (hn : ν ProductModel.unitInterval ≠ 0)
  (hg : DecisionGap μ ν a b c d)
include hn hg

theorem DecisionGap.eventually (hr : |u| ∈ Ioo a b)
    (h₁ : ∀ y, MapClusterPt y atTop (H.latentLoss X ω μ) ↔ y ∈ limitingCosts μ u)
    (h₂ : ∀ y, MapClusterPt y atTop (H.latentLoss X ω ν) ↔ y ∈ limitingCosts ν u) :
    ∀ᶠ n in atTop, H.latentLoss X ω μ n < c ∧ d < H.latentLoss X ω ν n :=
  (eventually_cost_lt hm (hg.gap _ hr).1 h₁).and (eventually_lt_cost hn (hg.gap _ hr).2 h₂)

theorem DecisionGap.ae_eventually [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H u X) (hb : H.Bounded) (hr : |u| ∈ Ioo a b) :
    ∀ᵐ ω ∂P, H.Growing X ω →
      ∀ᶠ n in atTop, H.latentLoss X ω μ n < c ∧ d < H.latentLoss X ω ν n := by
  filter_upwards [hx.ae_cost_limits hb (hr.2.le.trans hg.signal.2.2)] with ω hh ht
  exact hg.eventually hm hn hr (hh ht μ inferInstance hm) (hh ht ν inferInstance hn)

end Rati.SLT.DiscountProbe.ProbePlan
