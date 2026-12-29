/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.TailCostOrder

/-! # The magnitude of the reward away from zero

A symmetric amplitude erases the sign. We record the pushforward
under absolute value and separate out its mass on the positive ray.
-/

noncomputable section
namespace Rati.SLT.ProductModel.Edge
open MeasureTheory Set Filter
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s x y c k : ℝ}

def magnitudeLaw (μ : Measure ℝ) := (μ.restrict unitInterval).map (fun x => |x|)

def magnitudeTail (μ : Measure ℝ) (r : ℝ) := (magnitudeLaw μ).restrict (Ioi r)

instance (μ : Measure ℝ) [IsFiniteMeasure μ] : IsFiniteMeasure (magnitudeLaw μ) :=
  by unfold magnitudeLaw; infer_instance

instance (μ : Measure ℝ) [IsFiniteMeasure μ] (r : ℝ) : IsFiniteMeasure (magnitudeTail μ r) :=
  by unfold magnitudeTail; infer_instance

theorem magnitudeLaw_apply (μ : Measure ℝ) {S : Set ℝ} (hs : MeasurableSet S) :
    magnitudeLaw μ S = μ ((fun x => |x|) ⁻¹' S ∩ unitInterval) := by
  rw [magnitudeLaw, Measure.map_apply measurable_id'.abs hs,
    Measure.restrict_apply (measurable_id'.abs hs)]

theorem magnitudeLaw_total (μ : Measure ℝ) : magnitudeLaw μ univ = μ unitInterval := by
  rw [magnitudeLaw_apply _ MeasurableSet.univ, preimage_univ, univ_inter]

theorem magnitudeTail_total (μ : Measure ℝ) (r : ℝ) :
    magnitudeTail μ r univ = μ (outside r ∩ unitInterval) := by
  rw [magnitudeTail, Measure.restrict_apply MeasurableSet.univ, univ_inter,
    magnitudeLaw_apply _ measurableSet_Ioi]
  rfl

theorem magnitudeTail_eq (hz : μ {0} = 0) : magnitudeTail μ 0 = magnitudeLaw μ := by
  apply Measure.restrict_eq_self_of_ae_mem
  change ∀ᵐ x ∂magnitudeLaw μ, 0 < x
  rw [magnitudeLaw, ae_map_iff (by fun_prop) measurableSet_Ioi]
  exact (ae_reward_ne.mpr hz).mono fun _ hx => abs_pos.mpr hx

theorem magnitudeTail_restrict (μ : Measure ℝ) (r s : ℝ) :
    (magnitudeTail μ r).restrict (Ioi s) = magnitudeTail μ (max s r) := by
  rw [magnitudeTail, Measure.restrict_restrict measurableSet_Ioi, Ioi_inter_Ioi]
  rfl

theorem magnitudeTail_pos (μ : Measure ℝ) (hr : 0 ≤ r) :
    ∀ᵐ x ∂magnitudeTail μ r, 0 < x :=
  (ae_restrict_mem measurableSet_Ioi).mono fun _ hx => hr.trans_lt hx

theorem outerMass_integral (μ : Measure ℝ) (r : ℝ) :
    outerMass μ r = ∫ y, y⁻¹ ∂magnitudeTail μ r := by
  rw [outerMass, outerWeight, integral_indicator (outside_measurable r),
    magnitudeTail, magnitudeLaw, setIntegral_map measurableSet_Ioi (by fun_prop) (by fun_prop)]
  rfl

theorem outerValue_integral (μ : Measure ℝ) (r : ℝ) :
    outerValue μ r (fun x => x ^ 2) = ∫ y, y ∂magnitudeTail μ r := by
  rw [outer_square, magnitudeTail, magnitudeLaw,
    setIntegral_map measurableSet_Ioi (by fun_prop) (by fun_prop),
    Measure.restrict_restrict (measurable_id'.abs measurableSet_Ioi), inter_comm]
  rfl

theorem magnitudeTail_scale (hr : 0 ≤ r)
    (hh : magnitudeTail μ 0 = ENNReal.ofReal k • magnitudeTail ν 0) :
    magnitudeTail μ r = ENNReal.ofReal k • magnitudeTail ν r := by
  have he := congrArg (fun ρ : Measure ℝ => ρ.restrict (Ioi r)) hh
  rwa [Measure.restrict_smul, magnitudeTail_restrict, magnitudeTail_restrict, max_eq_left hr] at he

theorem restrict_positive_eq
    (hh : ∀ r > (0 : ℝ), μ.restrict (Ioi r) = ν.restrict (Ioi r)) :
    μ.restrict (Ioi 0) = ν.restrict (Ioi 0) := by
  have he : Ioi (0 : ℝ) = ⋃ n : ℕ, Ioi (1 / ((n : ℝ) + 1)) := by
    ext x
    rw [mem_Ioi, mem_iUnion]
    constructor
    · intro hx
      obtain ⟨n, hn⟩ := exists_nat_one_div_lt hx
      exact ⟨n, hn⟩
    rintro ⟨n, hn⟩
    exact lt_trans (by positivity) (show 1 / ((n : ℝ) + 1) < x from hn)
  rw [he, Measure.restrict_iUnion_congr]
  exact fun n => hh _ (by positivity)

theorem magnitudeTail_zero
    (hh : ∀ r > (0 : ℝ), magnitudeTail μ r = ENNReal.ofReal k • magnitudeTail ν r) :
    magnitudeTail μ 0 = ENNReal.ofReal k • magnitudeTail ν 0 := by
  rw [magnitudeTail, magnitudeTail, ← Measure.restrict_smul]
  refine restrict_positive_eq fun r hr => ?_
  rw [Measure.restrict_smul]
  exact hh r hr

end Rati.SLT.ProductModel.Edge
