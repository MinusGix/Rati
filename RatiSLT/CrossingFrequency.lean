/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DecisionInterval

/-! # A closed formula for the deployment share at a crossing price

The price determines how much of the boundary atom the posterior
has to include to attain indifference. Its complementary fraction
is the share of deployments in logarithmic Fisher time.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {r s u p q c a b ε : ℝ}
open Rati.Learning Rati.Learning.Occupation

def crossingRank (μ : Measure ℝ) (r c : ℝ) :=
  (outerValue μ r (fun x => x ^ 2) - c * outerMass μ r) /
    ((c - r ^ 2) * edgeMass μ r)

variable [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
  (hc : c ∈ crossingPrices μ r)
include hμ hc

theorem crossing_gap : r ^ 2 < c ∧ c < priorRadius μ ^ 2 := by
  obtain ⟨hr, hl⟩ := price_interior hc
  refine ⟨?_, hc.2.trans_le (profile_le_radius hμ r)⟩
  have hn := hc.1
  rw [costProfile_middle hr hl] at hn
  exact (cost_gt_square hr ((outer_radius_iff hμ hr).mpr hl) zero_le_one).trans hn

theorem crossing_atom : 0 < edgeMass μ r := by
  have he := (prices_nonempty hμ).mp ⟨c, hc⟩
  exact (edge_pos he.1).mpr he.2.2

theorem crossingRank_mem : crossingRank μ r c ∈ Ioo (0 : ℝ) 1 := by
  obtain ⟨hr, hl⟩ := price_interior hc
  have ho := (outer_radius_iff hμ hr).mpr hl
  have hd := mul_pos (sub_pos.mpr (crossing_gap hμ hc).1) (crossing_atom hμ hc)
  have ha := hc.1
  have hb := hc.2
  rw [costProfile_middle hr hl, Edge.cost, report_zero, lt_div_iff₀ ho] at hb
  rw [costProfile_middle hr hl, Edge.cost, report, edge_square,
    div_lt_iff₀ (denominator_pos ho zero_le_one)] at ha
  refine ⟨div_pos (sub_pos.mpr hb) hd, ?_⟩
  rw [crossingRank, div_lt_iff₀ hd]
  linarith only [ha]

theorem cost_crossingRank : Edge.cost μ r (crossingRank μ r c) = c := by
  obtain ⟨hr, hl⟩ := price_interior hc
  have ho := (outer_radius_iff hμ hr).mpr hl
  have hd := mul_pos (sub_pos.mpr (crossing_gap hμ hc).1) (crossing_atom hμ hc)
  have he : crossingRank μ r c * ((c - r ^ 2) * edgeMass μ r) =
      outerValue μ r (fun x => x ^ 2) - c * outerMass μ r := div_mul_cancel₀ _ hd.ne'
  rw [Edge.cost, report, edge_square,
    div_eq_iff (denominator_pos ho (crossingRank_mem hμ hc).1.le).ne']
  linarith only [he]

omit hc in
theorem NormalSignal.crossing_frequency {Ω : Type*} {X : ℕ → Ω → Bool} {H : ProbePlan}
    {ω : Ω} (h : H.NormalSignal u X ω) (hp : c ∈ crossingPrices μ |u|) :
    Tendsto (fraction (H.fisherStep u X ω) (fun i => H.latentLoss X ω μ i < c))
      atTop (𝓝 (1 - crossingRank μ |u| c)) := by
  obtain ⟨hr, hl⟩ := price_interior hp
  have hd := h.deployment_curve (hl.trans_le (priorRadius_mem hμ).2) (abs_pos.mp hr)
    ((outer_radius_iff hμ hr).mpr hl) (crossing_atom hμ hp)
  have he := hd.tendsto_at (Ioo_subset_Icc_self (crossingRank_mem hμ hp))
  simp only [cost_crossingRank hμ hp] at he
  exact he

/-- No prior integrals are needed once the two extreme costs are known. -/
theorem crossingRank_endpoints :
    crossingRank μ r c =
      (costProfile μ r 0 - c) * (costProfile μ r 1 - r ^ 2) /
        ((c - r ^ 2) * costWidth μ r) := by
  obtain ⟨hr, hl⟩ := price_interior hc
  have ho := (outer_radius_iff hμ hr).mpr hl
  have he := crossing_atom hμ hc
  have hg := sub_pos.mpr (crossing_gap hμ hc).1
  have hw := (price_iff _ _).mp ⟨c, hc⟩
  have hd := denominator_pos ho zero_le_one
  rw [crossingRank, div_eq_div_iff (mul_pos hg he).ne' (mul_pos hg hw).ne', costWidth,
    costProfile_middle hr hl, costProfile_middle hr hl, Edge.cost, report_zero,
    report, edge_square]
  field_simp
  ring

end Rati.SLT.DiscountProbe.ProbePlan
