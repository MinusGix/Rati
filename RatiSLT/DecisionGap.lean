/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.DenseCosts

/-! # A price gap over an open range of signals

Two distinct positive magnitude laws force strictly separated
cost intervals. One common open range of prices works throughout
an open interval of signal magnitudes, even across boundary atoms.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ ν : Measure ℝ} {r s u p q c a b d ε : ℝ}

structure DecisionGap (μ ν : Measure ℝ) (a b c d : ℝ) : Prop where
  signal : 0 < a ∧ a < b ∧ b ≤ 1
  price : 0 < c ∧ c < d ∧ d < 1
  gap : ∀ r ∈ Ioo a b, costProfile μ r 0 < c ∧ d < costProfile ν r 1

def HasDecisionGap (μ ν : Measure ℝ) := ∃ a b c d : ℝ, DecisionGap μ ν a b c d

variable [IsFiniteMeasure μ] [IsFiniteMeasure ν]
  (hm : μ ProductModel.unitInterval ≠ 0) (hn : ν ProductModel.unitInterval ≠ 0)
include hm hn

theorem gap_of_separation (hr : r ∈ Ioo (0 : ℝ) 1)
    (he : costProfile μ r 0 < costProfile ν r 1) : HasDecisionGap μ ν := by
  obtain ⟨c, hc, hd⟩ := exists_between he
  obtain ⟨d, hcd, he'⟩ := exists_between hd
  have ha := (zeroCost_nonneg μ).trans ((zeroCost_le_profile hm r).trans (profile_endpoints hm r))
  have hb := (profile_endpoints hn r).trans (profile_le_radius hn r)
  have h₁ := pow_le_pow_left₀ (priorRadius_mem hn).1 (priorRadius_mem hn).2 2
  rw [one_pow] at h₁
  have hl := (costProfile_right hm hr.1).eventually (gt_mem_nhds hc)
  obtain ⟨s, hs, hi⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hl
  refine ⟨r, min 1 s, c, d, ⟨hr.1, lt_min hr.2 hs, min_le_left _ _⟩,
    ⟨ha.trans_lt hc, hcd, he'.trans_le (hb.trans h₁)⟩, fun x hx => ?_⟩
  exact ⟨hi ⟨hx.1, hx.2.trans_le (min_le_right _ _)⟩,
    he'.trans_le ((profile_endpoints hn _).trans (profile_order hn hx.1))⟩

theorem gap_of_distinct_laws (he : positiveLaw μ ≠ positiveLaw ν) :
    HasDecisionGap μ ν ∨ HasDecisionGap ν μ := by
  have hi := mt (rational_costs_iff hm hn).mp he
  obtain ⟨q, hq, hx⟩ := not_forall.mp hi |>.imp fun _ h => not_imp.mp h
  rw [limitingCosts_eq, limitingCosts_eq, abs_of_pos hq.1] at hx
  by_cases ha : costProfile μ q 0 < costProfile ν q 1
  · exact Or.inl (gap_of_separation hm hn hq ha)
  refine Or.inr (gap_of_separation hn hm hq (lt_of_not_ge fun hb => hx ?_))
  exact ⟨max (costProfile μ q 1) (costProfile ν q 1),
    ⟨le_max_left _ _, max_le (profile_endpoints hm _) (le_of_not_gt ha)⟩,
    le_max_right _ _, max_le hb (profile_endpoints hn _)⟩

theorem HasDecisionGap.distinct (h : HasDecisionGap μ ν) : positiveLaw μ ≠ positiveLaw ν := by
  obtain ⟨a, b, c, d, h⟩ := h
  obtain ⟨r, hr, hs⟩ := exists_between h.signal.2.1
  obtain ⟨hl, hu⟩ := h.gap r ⟨hr, hs⟩
  intro he
  rw [profile_of_positive_law hm hn (samePositiveLaw_iff.mpr he) (h.signal.1.trans hr)] at hl
  exact (hl.trans (h.price.2.1.trans hu)).not_ge (profile_endpoints hn r)

theorem distinct_laws_iff_gap :
    positiveLaw μ ≠ positiveLaw ν ↔ HasDecisionGap μ ν ∨ HasDecisionGap ν μ :=
  ⟨gap_of_distinct_laws hm hn, fun h => h.elim (fun g => g.distinct hm hn)
    fun g => (g.distinct hn hm).symm⟩

end Rati.SLT.DiscountProbe.ProbePlan
