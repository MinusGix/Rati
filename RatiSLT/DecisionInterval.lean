/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.MarginCrossing
import RatiSLT.OscillationSum

/-! # At most one magnitude can sustain decisions on both sides of a price

At a fixed price, ask for infinitely many deployments and rejections
with cost bounded away from indifference. This excludes fluctuations
of vanishing size around the price itself.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {r s u p q c a b ε : ℝ}
open Rati.Learning ScaleIdentity

variable {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan} {ω : Ω}

/-- Prices that lie strictly between attainable limiting costs. -/
def crossingPrices (μ : Measure ℝ) (r : ℝ) :=
  Ioo (costProfile μ r 1) (costProfile μ r 0)

theorem price_iff (μ : Measure ℝ) (r : ℝ) :
    (crossingPrices μ r).Nonempty ↔ 0 < costWidth μ r :=
  nonempty_Ioo.trans sub_pos.symm

theorem price_interior (hc : c ∈ crossingPrices μ r) :
    0 < r ∧ r < priorRadius μ := by
  have hw := (price_iff _ _).mp ⟨c, hc⟩
  by_cases hr : r ≤ 0
  · simp [costWidth, costProfile, hr] at hw
  refine ⟨not_le.mp hr, ?_⟩
  by_contra hl
  simp [costWidth, costProfile, hr, hl] at hw

variable [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
include hμ

theorem prices_nonempty : (crossingPrices μ r).Nonempty ↔ r ∈ unstableRadii μ :=
  (price_iff _ _).trans (costWidth_pos hμ)

theorem crossingPrices_disjoint (hrs : r < s) :
    Disjoint (crossingPrices μ r) (crossingPrices μ s) := by
  exact Set.disjoint_left.mpr fun _ ha hb => ha.2.not_ge ((profile_order hμ hrs).trans hb.1.le)

/-- A single price picks out at most one signal magnitude, even
when the set of exceptional magnitudes is dense. -/
theorem crossing_unique (c : ℝ) : {r | c ∈ crossingPrices μ r}.Subsingleton := by
  intro r hr s hs
  rcases lt_trichotomy r s with h | h | h
  · exact (Set.disjoint_left.mp (crossingPrices_disjoint hμ h) hr hs).elim
  · exact h
  exact (Set.disjoint_left.mp (crossingPrices_disjoint hμ h) hs hr).elim

theorem latentLoss_range (H : ProbePlan) (X : ℕ → Ω → Bool) (ω : Ω) (n : ℕ) :
    H.latentLoss X ω μ n ∈ Icc 0 (priorRadius μ ^ 2) := by
  have hc : Continuous (H.signalLikelihood X n ω) := continuous_likelihood _ _
  have hp := slice_positive hc (likelihood_pos _ _)
  have ht := prior_mass_pos hμ (continuous_slice hc) hp
  refine ⟨div_nonneg (integral_nonneg fun x => mul_nonneg (sq_nonneg x) (hp x).le) ht.le, ?_⟩
  exact priorCost_le_radius hμ (continuous_slice hc).integrableOn_Icc (fun x => (hp x).le) ht

omit hμ [IsFiniteMeasure μ] in
theorem Follows.ae_margin_crossings [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1) :
    ∀ᵐ ω ∂P, ∀ μ : Measure ℝ, IsFiniteMeasure μ →
      μ ProductModel.unitInterval ≠ 0 → ∀ c, CrossesWithMargin (H.latentLoss X ω μ) c ↔
        H.Growing X ω ∧ c ∈ crossingPrices μ |u| := by
  filter_upwards [hx.ae_cost_limits hb hu, hx.ae_finite] with ω h hf μ hm hμ c
  by_cases ht : H.Growing X ω
  · rw [and_iff_right ht]
    refine crosses_iff_between (latentLoss_range hμ _ _ _) fun x => ?_
    rw [h ht μ hm hμ, limitingCosts_eq]
  obtain ⟨_, hs⟩ := hf ht
  exact iff_of_false (fun hc => hc.not_tendsto _ (hs.latent_limit hu hμ)) (fun he => ht he.1)

theorem NormalSignal.profile_cluster (hn : u ≠ 0) (h : H.NormalSignal u X ω) (c : ℝ) :
    MapClusterPt c atTop (H.latentLoss X ω μ) ↔ c ∈ limitingCosts μ u := by
  rw [limitingCosts, ite_eq_right hn, h.radius_limits hn hμ]
  split <;> rfl

theorem cost_extrema
    (hh : ∀ c, MapClusterPt c atTop (H.latentLoss X ω μ) ↔ c ∈ limitingCosts μ u) :
    liminf (H.latentLoss X ω μ) atTop = costProfile μ |u| 1 ∧
      limsup (H.latentLoss X ω μ) atTop = costProfile μ |u| 0 := by
  have ha : IsBoundedUnder (· ≤ ·) atTop (H.latentLoss X ω μ) :=
    isBoundedUnder_of_eventually_le (Eventually.of_forall fun n => (latentLoss_range hμ _ _ _ n).2)
  have hb : IsBoundedUnder (· ≥ ·) atTop (H.latentLoss X ω μ) :=
    isBoundedUnder_of_eventually_ge (Eventually.of_forall fun n => (latentLoss_range hμ _ _ _ n).1)
  simp only [limitingCosts_eq] at hh
  have hd := profile_endpoints hμ |u|
  have hl := (hh _).mpr (left_mem_Icc.mpr hd)
  have hu := (hh _).mpr (right_mem_Icc.mpr hd)
  exact ⟨le_antisymm (hl.liminf_le hb)
    ((hh _).mp (MapClusterPt.liminf ha.isCoboundedUnder_ge hb)).1,
    le_antisymm ((hh _).mp (MapClusterPt.limsup hb.isCoboundedUnder_le ha)).2 (hu.le_limsup ha)⟩

omit hμ [IsFiniteMeasure μ] in
theorem Follows.ae_cost_extrema [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (hx : Follows P H u X) (hb : H.Bounded) (hu : |u| ≤ 1) :
    ∀ᵐ ω ∂P, H.Growing X ω → ∀ μ : Measure ℝ, IsFiniteMeasure μ →
      μ ProductModel.unitInterval ≠ 0 →
        liminf (H.latentLoss X ω μ) atTop = costProfile μ |u| 1 ∧
          limsup (H.latentLoss X ω μ) atTop = costProfile μ |u| 0 := by
  filter_upwards [hx.ae_cost_limits hb hu] with ω hh ht μ hm hμ
  exact cost_extrema hμ (hh ht μ hm hμ)

end Rati.SLT.DiscountProbe.ProbePlan
