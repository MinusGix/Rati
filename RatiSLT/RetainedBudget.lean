/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledCriterion
import RatiSLT.BatchLinkBudget
import Rati.Learning.BinaryAccumulation

/-!
# The contribution of a panel of one-bit replies

For odd orders one action can contribute. For even orders two
are necessary. The cap on within-record information matters when
even a large panel can have arbitrarily weak total link strength.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {k j : ℕ} {μ ν : Population}

def linkWeight (S : Schedule) (L : Links S Y) (k i : ℕ) :=
  if width k ≤ S.m i then
    BinaryLink.total (L i) * min 1 (info (S.m i) (S.d i)) ^ k else 0

def RetainedOrder (S : Schedule) (L : Links S Y) (k : ℕ) := ¬ Summable (linkWeight S L k)

theorem linkWeight_nonneg (S : Schedule) (L : Links S Y) (k i : ℕ) :
    0 ≤ linkWeight S L k i := by
  have ht := total_nonneg (L i)
  have hi : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
  unfold linkWeight
  split <;> positivity

theorem RetainedOrder.lower (h : RetainedOrder S L k) (hj : j ≤ k) (hw : width j ≤ width k) :
    RetainedOrder S L j := by
  intro hs
  refine h (Summable.of_nonneg_of_le (linkWeight_nonneg _ _ _) (fun i => ?_) hs)
  by_cases hm : width k ≤ S.m i
  · rw [linkWeight, linkWeight, ite_eq_left hm, ite_eq_left (hw.trans hm)]
    have hn : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
    exact mul_le_mul_of_nonneg_left
      (pow_le_pow_of_le_one (le_min zero_le_one hn) (min_le_left _ _) hj) (total_nonneg _)
  rw [linkWeight, ite_eq_right hm]
  exact linkWeight_nonneg _ _ _ _

theorem from_retained_moment_iff (S : Schedule) (L : Links S Y) (hk : 0 < k) :
    FromMoments (RetainedOrder S L) (moment k) ↔ RetainedOrder S L k :=
  from_parity_moment_iff (fun h hj he => h.lower hj he.le) hk

open MeasureTheory.LevyProkhorov in
theorem from_retained_law_iff (S : Schedule) (L : Links S Y) :
    FromMoments (RetainedOrder S L) (probabilityMeasureHomeomorph (Ω := Signal)) ↔
    ∀ j, 0 < j → RetainedOrder S L j :=
  from_parity_law_iff (fun h hj he => h.lower hj he.le)

theorem RetainedOrder.pooled (h : RetainedOrder S L k) : Pooled S k := by
  intro hs
  refine h (Summable.of_nonneg_of_le (linkWeight_nonneg _ _ _) (fun i => ?_) hs)
  unfold linkWeight pooledWeight effective
  split
  · have hn : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
    exact mul_le_mul_of_nonneg_right (total_bound _) (by positivity)
  exact le_rfl

theorem retainedOrder_full (ht : ∀ i, BinaryLink.total (L i) = S.N i) :
    RetainedOrder S L k ↔ Pooled S k := by
  unfold RetainedOrder Pooled linkWeight
  simp only [pooledWeight, effective, ht]

theorem LinkEnough.retainedOrder (h : LinkEnough S L k) (hm : ∀ᶠ i in atTop, width k ≤ S.m i) :
    RetainedOrder S L k := by
  intro hs
  obtain ⟨i, hi, ha, hb⟩ := (hm.and ((h.eventually (eventually_ge_atTop 1)).and
    (hs.tendsto_atTop_zero.eventually (gt_mem_nhds zero_lt_one)))).exists
  rw [linkWeight, ite_eq_left hi] at hb
  exact hb.not_ge ha

end Rati.SLT.DiscountProbe.FreshPanel
