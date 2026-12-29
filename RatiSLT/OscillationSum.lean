/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.CostProfile
import RatiSLT.ExceptionalRadii

/-! # Total width of posterior cost oscillations

Although exceptional magnitudes can be dense, only finitely many
can produce an oscillation of any fixed positive size.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.ProbePlan
open MeasureTheory Set Filter ProductModel ProductModel.Edge
open scoped ENNReal Topology

variable {μ : Measure ℝ} {r s u p q c a b ε : ℝ}

variable [IsFiniteMeasure μ] (hμ : μ ProductModel.unitInterval ≠ 0)
include hμ

theorem costWidth_pos : 0 < costWidth μ r ↔ r ∈ unstableRadii μ := by
  change 0 < costWidth μ r ↔ 0 < r ∧ r < priorRadius μ ∧ _
  by_cases hr : 0 < r
  · by_cases hl : r < priorRadius μ
    · rw [costWidth, costProfile_middle hr hl, costProfile_middle hr hl, sub_pos,
        and_iff_right hr, and_iff_right hl, ← edge_pos hr]
      have ho := (outer_radius_iff hμ hr).mpr hl
      refine ⟨fun h => ?_, fun he => cost_decreasing hr ho he
        (left_mem_Icc.mpr zero_le_one) (right_mem_Icc.mpr zero_le_one) zero_lt_one⟩
      rcases (edgeMass_nonneg μ r).eq_or_lt with hz | hp
      · exact (h.ne ((cost_fixed_iff hr ho _).mpr ⟨hz.symm, rfl⟩ 1
          (right_mem_Icc.mpr zero_le_one))).elim
      exact hp
    simp [costWidth, costProfile, hr.not_ge, hl]
  simp [costWidth, costProfile, not_lt.mp hr, hr]

theorem costWidth_sum (T : Finset ℝ) :
    ∑ r ∈ T, costWidth μ r ≤ priorRadius μ ^ 2 - zeroCost μ := by
  suffices ∀ b, zeroCost μ ≤ b → (∀ r ∈ T, costProfile μ r 0 ≤ b) →
      ∑ r ∈ T, costWidth μ r ≤ b - zeroCost μ from
    this _ (zeroCost_le_radius hμ) (fun r _ => profile_le_radius hμ r)
  induction T using Finset.induction_on_max with
  | empty =>
    intro b hb _
    simpa only [Finset.sum_empty] using sub_nonneg.mpr hb
  | insert a T hlt ih =>
    intro b _ ht
    have ha := ht a (Finset.mem_insert_self _ _)
    have hs := ih _ (zeroCost_le_profile hμ a) (fun r hr => profile_order hμ (hlt r hr))
    rw [Finset.sum_insert (show a ∉ T from fun h => (hlt a h).false), costWidth]
    linarith only [ha, hs]

theorem costWidth_summable : Summable (costWidth μ) :=
  summable_of_sum_le (costWidth_nonneg hμ) (costWidth_sum hμ)

theorem costWidth_total : ∑' r : ℝ, costWidth μ r ≤ priorRadius μ ^ 2 - zeroCost μ :=
  (costWidth_summable hμ).tsum_le_of_sum_le (costWidth_sum hμ)

theorem costWidth_card (T : Finset ℝ) (ht : ∀ r ∈ T, ε ≤ costWidth μ r) :
    T.card * ε ≤ priorRadius μ ^ 2 - zeroCost μ := by
  have hs := (Finset.sum_le_sum ht).trans (costWidth_sum hμ T)
  simpa only [Finset.sum_const, nsmul_eq_mul] using hs

theorem costWidth_finite (hε : 0 < ε) : {r | ε ≤ costWidth μ r}.Finite := by
  by_contra hi
  obtain ⟨n, hn⟩ := exists_nat_gt ((priorRadius μ ^ 2 - zeroCost μ) / ε)
  obtain ⟨T, ht, he⟩ := Set.Infinite.exists_subset_card_eq hi n
  have hh := costWidth_card hμ T (ε := ε) (fun _ h => ht h)
  rw [he] at hh
  exact ((div_lt_iff₀ hε).mp hn).not_ge hh

end Rati.SLT.DiscountProbe.ProbePlan
