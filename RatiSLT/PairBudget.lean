/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationOverlap
import RatiSLT.PairAffinity
import RatiSLT.BatchIdentification

/-! # The testing threshold for two overlapping populations

Here the record length need only be at least two. Even when it
is below the first differing order, enough people can separate a
given pair of populations.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}

/-- The information raised to the kth power, summed across people.
This quantity can grow with a single very long record. -/
def Budget (S : Schedule) (k : ℕ) : Prop :=
  Tendsto (fun i => (S.N i : ℝ) * info (S.m i) (S.d i) ^ k) atTop atTop

theorem enough_iff_budget (S : Schedule) (k : ℕ) :
    Enough S k ↔ Tendsto S.N atTop atTop ∧ Budget S k := enough_iff _ _

theorem MatchBelow.test_lower (h : MatchBelow k μ ν) (hk : 0 < k) :
    ∃ C > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ), ∀ m N : ℕ,
      exp (-(C * (N * info m d ^ k))) ≤
        √(1 - tvDist (((records m d).population μ).iid N)
          (((records m d).population ν).iid N)) * √2 := by
  obtain ⟨C, hc, ht⟩ := h.log_bound hk
  refine ⟨C, hc, ?_⟩
  filter_upwards [ht, self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)]
    with d hi hd hd' m N
  refine le_trans ?_ (ProbDist.affinity_overlap _ _)
  rw [bhattacharyya_iid]
  change _ ≤ affinity m d μ ν ^ N
  have hp := affinity_pos (show |d| ≤ 1 by rw [abs_of_pos hd]; exact le_of_lt hd') m μ ν
  rw [← exp_log (pow_pos hp N), log_pow, Real.exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left (hi m) (Nat.cast_nonneg (α := ℝ) N)]

theorem Separated.budget (ho : Separated S μ ν) (hs : Vanishing S) (hk : 0 < k)
    (h : MatchBelow k μ ν) : Budget S k := by
  obtain ⟨C, hc, ht⟩ := h.test_lower hk
  have hd : Tendsto S.d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hs.limit, hs.positive⟩
  unfold Separated at ho
  have hh := ho.sqrt.mul_const (√2)
  rw [Real.sqrt_zero, zero_mul] at hh
  refine tendsto_atTop.mpr fun b => ?_
  filter_upwards [hd.eventually ht, hh.eventually (gt_mem_nhds (exp_pos (-(C*b))))] with i hi hi'
  have hb := (hi (S.m i) (S.N i)).trans_lt hi'
  rw [Real.exp_lt_exp, neg_lt_neg_iff] at hb
  exact (lt_of_mul_lt_mul_left hb hc.le).le

theorem separated_iff_of_overlap (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 2 ≤ S.m i)
    (hk : 0 < k) (h : MatchBelow k μ ν) (he : moment k μ ≠ moment k ν)
    (ho : ¬ (μ : Measure Signal) ⟂ₘ (ν : Measure Signal)) :
    Separated S μ ν ↔ Enough S k :=
  ⟨fun ht => (enough_iff_budget _ _).mpr ⟨ht.people ho, ht.budget hs hk h⟩,
    h.separated hk he hs hm⟩

theorem separated_iff_of_growing (hs : Vanishing S) (hm : ∀ᶠ i in atTop, 2 ≤ S.m i)
    (hk : 0 < k) (h : MatchBelow k μ ν) (he : moment k μ ≠ moment k ν)
    (hN : Tendsto S.N atTop atTop) :
    Separated S μ ν ↔ Budget S k :=
  ⟨fun ht => ht.budget hs hk h, fun hb =>
    h.separated hk he hs hm ((enough_iff_budget _ _).mpr ⟨hN, hb⟩)⟩

end Rati.SLT.DiscountProbe.FreshPanel
