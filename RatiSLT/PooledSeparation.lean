/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PooledOrders
import RatiSLT.OneActionLaw
import RatiSLT.PairAffinity
import Rati.Learning.CodingAffinity

/-! # Necessity of accumulated information

A disagreement invisible at every pooled order leaves a finite
total negative log affinity. Separate out the one-action panels,
where the first odd discrepancy can be of higher order than the
first discrepancy.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {N : ℕ}

theorem record_positive (μ : Population) (a : Row m) (d : ℝ) :
    0 < (records m d).population μ a := by
  have hp (x : Signal) : 0 < (records m d).law x a := reference_pos m d x.val a
  have hs : Function.support (fun x => (records m d).law x a) = univ :=
    eq_univ_of_forall fun x => (hp x).ne'
  change 0 < ∫ x, (records m d).law x a ∂(μ : Measure Signal)
  rw [integral_pos_iff_support_of_nonneg (fun x => (hp x).le)
    ((records m d).integrable _ a), hs, measure_univ]
  exact zero_lt_one

theorem record_affinity_positive (m : ℕ) (d : ℝ) (μ ν : Population) :
    0 < affinity m d μ ν :=
  Finset.sum_pos (fun a _ => sqrt_pos.mpr (mul_pos (record_positive μ a d)
    (record_positive _ _ _))) Finset.univ_nonempty

def panelCost (S : Schedule) (μ ν : Population) (i : ℕ) :=
  (S.N i : ℝ) * -log (affinity (S.m i) (S.d i) μ ν)

theorem panelCost_nonneg (S : Schedule) (μ ν : Population) (i : ℕ) :
    0 ≤ panelCost S μ ν i :=
  mul_nonneg (Nat.cast_nonneg _)
    (neg_nonneg.mpr (log_nonpos (record_affinity_positive _ _ _ _).le
      (bhattacharyya_le_one _ _)))

theorem pooled_overlap_iff (S : Schedule) (μ ν : Population) :
    Tendsto (fun n => 1 - tvDist (S.pooled n μ) (S.pooled n ν)) atTop (𝓝 0) ↔
      ¬ Summable (panelCost S μ ν) := by
  have he (i) : bhattacharyya (S.experiments i μ) (S.experiments i ν) =
      affinity (S.m i) (S.d i) μ ν ^ S.N i := bhattacharyya_iid _ _ _
  unfold Schedule.pooled
  rw [accumulated_separation_iff (fun i => (he i).symm ▸
    pow_pos (record_affinity_positive _ _ _ _) (S.N i))]
  unfold panelCost
  simp only [he, log_pow, mul_neg]

theorem MatchOddBelow.single_log (h : MatchOddBelow k μ ν) :
    ∃ C > 0, ∀ᶠ d in 𝓝[>] (0 : ℝ),
      -log (affinity 1 d μ ν) ≤ C * info 1 d ^ k := by
  obtain ⟨c, hc, ht⟩ := h.single_bound
  refine ⟨4 * c ^ 2, by positivity, ?_⟩
  filter_upwards [ht, self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2))]
    with d hi hd hd'
  change 0 < d at hd
  have he : |d| ≤ 1 / 2 := (abs_of_pos hd).trans_le hd'.le
  have hh := ProbDist.log_affinity (fair_pos 1) (single_floor he μ) (single_floor he ν)
    (by norm_num)
  rw [single_distance] at hh
  have hb := hh.trans (sq_le_sq.mpr (hi.trans (le_abs_self _)))
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul] at hb
  rw [info, Nat.cast_one, one_mul, affinity]
  linarith

private theorem single_cost (hs : Vanishing S)
    (h : ∀ j, 0 < j → Pooled S j → moment j μ = moment j ν) :
    Summable (fun i => if S.m i = 1 then panelCost S μ ν i else 0) := by
  by_cases hn : ∃ j, Odd j ∧ moment j μ ≠ moment j ν
  · obtain ⟨j, hj, ha, he⟩ := first_odd_difference hn
    have hh := not_not.mp (mt (pooled_iff_uncapped S j).mpr (fun hp => he (h j hj.pos hp)))
    obtain ⟨C, hc, ht⟩ := ha.single_log
    refine Summable.of_norm_bounded_eventually_nat (hh.mul_left C) ?_
    filter_upwards [hs.right.eventually ht] with i hi
    by_cases hm : S.m i = 1
    · rw [ite_eq_left hm, Real.norm_of_nonneg (panelCost_nonneg _ _ _ _), panelCost,
        width_odd hj, hm, ite_eq_left le_rfl, mul_left_comm]
      exact mul_le_mul_of_nonneg_left hi (Nat.cast_nonneg _)
    rw [ite_eq_right hm, norm_zero]
    have hv : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
    split <;> positivity
  push Not at hn
  refine (summable_zero (α := ℝ)).congr_atTop ?_
  filter_upwards [hs.positive] with i hi
  split
  · rename_i hm
    rw [panelCost, hm, affinity, one_action_eq hn hi.ne', Coding.affinity_self,
      log_one, neg_zero, mul_zero]
  rfl

private theorem other_cost (hs : Vanishing S) (hk : 0 < k) (ha : MatchBelow k μ ν)
    (hn : ¬ Pooled S k) :
    Summable (fun i => if S.m i = 1 then 0 else panelCost S μ ν i) := by
  have hh := not_not.mp (mt (pooled_iff_uncapped S k).mpr hn)
  obtain ⟨C, hc, ht⟩ := ha.log_bound hk
  refine Summable.of_norm_bounded_eventually_nat (hh.mul_left C) ?_
  filter_upwards [hs.right.eventually ht] with i hi
  have hv : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
  split
  · rw [norm_zero]
    split <;> positivity
  rename_i hm
  rw [Real.norm_of_nonneg (panelCost_nonneg _ _ _ _), panelCost]
  refine (mul_le_mul_of_nonneg_left (hi (S.m i)) (Nat.cast_nonneg (S.N i))).trans ?_
  rw [mul_left_comm]
  split
  · exact le_rfl
  rename_i hw
  have he : S.m i = 0 := by have := width_le_two k; omega
  simp [he, info, zero_pow hk.ne']

theorem summable_cost (hs : Vanishing S)
    (h : ∀ j, 0 < j → Pooled S j → moment j μ = moment j ν) :
    Summable (panelCost S μ ν) := by
  by_cases hn : μ = ν
  · subst ν
    unfold panelCost
    simp [affinity, Coding.affinity_self]
  obtain ⟨k, hk, ha, he⟩ := first_difference hn
  have ht := (single_cost hs h).add (other_cost hs hk ha fun hp => he (h k hk hp))
  exact ht.congr fun i => by split <;> simp

theorem pooled_single_law (hm : ∀ i, S.m i = 1)
    (h : ∀ j, Odd j → moment j μ = moment j ν) (n : ℕ) :
    S.pooled n μ = S.pooled n ν := by
  have he (i) : S.experiments i μ = S.experiments i ν := by
    have hh : (records (S.m i) (S.d i)).population μ =
        (records (S.m i) (S.d i)).population ν := by
      rw [hm]
      by_cases hd : S.d i = 0
      · rw [hd]
        ext a
        change (∫ x : Signal, (choice (0 * x.val)).iid 1 a ∂(μ : Measure Signal)) =
          ∫ x : Signal, (choice (0 * x.val)).iid 1 a ∂(ν : Measure Signal)
        simp
      exact one_action_eq h hd
    exact congrArg (fun p => ProbDist.iid p (S.N i)) hh
  unfold Schedule.pooled accumulated
  simp_rw [he]

end Rati.SLT.DiscountProbe.FreshPanel
