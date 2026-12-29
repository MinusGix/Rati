/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RightCost

/-! # One subsequential cost per signal on a dense set suffices

The chosen cost may be anywhere in the interval, with a different
choice at every signal. In particular every sampled signal may have
genuinely oscillating posterior cost.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b ε : ℝ}

def DenseCostMatch (μ ν : Measure ℝ) : Prop :=
  ∀ a b : ℝ, 0 ≤ a → a < b → b ≤ 1 →
    ∃ r ∈ Ioo a b, (limitingCosts μ r ∩ limitingCosts ν r).Nonempty

namespace DenseCostMatch

theorem symm (h : DenseCostMatch μ ν) : DenseCostMatch ν μ := by
  intro a b ha hab hb
  obtain ⟨r, hr, hc⟩ := h a b ha hab hb
  exact ⟨r, hr, inter_comm _ _ ▸ hc⟩

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (h : DenseCostMatch μ ν) (hm : μ ProductModel.unitInterval ≠ 0)
  (hn : ν ProductModel.unitInterval ≠ 0)
include h hm hn

omit [IsFiniteMeasure ν] in
theorem radius_le : priorRadius μ ≤ priorRadius ν := by
  by_contra! hh
  obtain ⟨x, hx, y, h₁, h₂⟩ :=
    h _ _ (priorRadius_mem hn).1 hh (priorRadius_mem hm).2
  have hp := (priorRadius_mem hn).1.trans_lt hx.1
  rw [limitingCosts_eq, abs_of_pos hp, costProfile_middle hp hx.2,
    costProfile_middle hp hx.2] at h₁
  rw [limitingCosts, ite_eq_right hp.ne', abs_of_pos hp, ite_eq_right hx.1.not_gt,
    mem_singleton_iff] at h₂
  have hg := cost_gt_square hp ((outer_radius_iff hm hp).mpr hx.2) zero_le_one
  exact (pow_lt_pow_left₀ hx.1 (priorRadius_mem hn).1 (by decide : 2 ≠ 0)).not_ge
    ((hg.le.trans h₁.1).trans_eq h₂)

theorem upper_le (hr : r ∈ Ioo (0 : ℝ) 1) : costProfile μ r 0 ≤ costProfile ν r 0 := by
  by_contra! hh
  have he := (costProfile_right hn hr.1).eventually (gt_mem_nhds hh)
  obtain ⟨b, hb, hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp he
  obtain ⟨x, hx, y, h₁, h₂⟩ := h r (min 1 b) hr.1.le (lt_min hr.2 hb) (min_le_left _ _)
  have hp := hr.1.trans hx.1
  rw [limitingCosts_eq, abs_of_pos hp] at h₁ h₂
  have ht : costProfile ν x 0 < costProfile μ r 0 :=
    hi ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩
  exact ht.not_ge (((profile_order hm hx.1).trans h₁.1).trans h₂.2)

theorem identifies : positiveLaw μ = positiveLaw ν := by
  apply (upper_iff_conditional hm hn).mp
  intro x hx
  rcases hx.2.eq_or_lt with he | hl
  · rw [he, profile_one hm, profile_one hn, le_antisymm (h.radius_le hm hn)
      (h.symm.radius_le hn hm)]
  exact le_antisymm (h.upper_le hm hn ⟨hx.1, hl⟩) (h.symm.upper_le hn hm ⟨hx.1, hl⟩)

end DenseCostMatch

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (hm : μ ProductModel.unitInterval ≠ 0) (hn : ν ProductModel.unitInterval ≠ 0)
include hm hn

theorem rational_costs_iff :
    (∀ q : ℚ, (q : ℝ) ∈ Ioo (0 : ℝ) 1 →
      (limitingCosts μ q ∩ limitingCosts ν q).Nonempty) ↔
      positiveLaw μ = positiveLaw ν := by
  constructor
  · intro h
    refine DenseCostMatch.identifies ?_ hm hn
    intro a b ha hab hb
    obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hab
    exact ⟨q, ⟨hq, hq'⟩, h q ⟨ha.trans_lt hq, hq'.trans_le hb⟩⟩
  intro he q hq
  rw [(positive_limits_iff hm hn).mpr he _ (abs_pos.mpr hq.1.ne')
    ((abs_of_pos hq.1).trans_le hq.2.le), inter_self, limitingCosts_eq]
  exact nonempty_Icc.mpr (profile_endpoints hn _)

theorem dense_costs_iff : DenseCostMatch μ ν ↔ positiveLaw μ = positiveLaw ν := by
  refine ⟨fun hh => hh.identifies hm hn, fun he a b ha hab hb => ?_⟩
  obtain ⟨q, hq, hq'⟩ := exists_rat_btwn hab
  exact ⟨q, ⟨hq, hq'⟩, (rational_costs_iff hm hn).mpr he q
    ⟨ha.trans_lt hq, hq'.trans_le hb⟩⟩

end Rati.SLT.DiscountProbe.ProbePlan
