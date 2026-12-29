/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.OddContrast
import RatiSLT.PairTesting

/-! # The additional testing condition for recurring one-action stages -/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
variable {S : Schedule}

/-- The effective sample size need only diverge along stages
with exactly one action per person. -/
def SingleBudget (S : Schedule) (k : ℕ) : Prop :=
  ∀ b : ℝ, ∀ᶠ i in atTop, S.m i = 1 → b ≤ S.N i * (S.d i ^ 2) ^ k

theorem Budget.single (h : Budget S k) : SingleBudget S k := by
  intro b
  filter_upwards [h.eventually (eventually_ge_atTop b)] with i hi hm
  simpa [info, hm] using hi

theorem Budget.positive_length (h : Budget S k) (hk : 0 < k) :
    ∀ᶠ i in atTop, 0 < S.m i := by
  filter_upwards [h.eventually (eventually_gt_atTop 0)] with i hi
  exact Nat.pos_of_ne_zero fun he => by simp [info, he, zero_pow hk.ne'] at hi

theorem SingleBudget.lower (h : SingleBudget S k) (hs : Vanishing S) (hj : j ≤ k) :
    SingleBudget S j := by
  intro b
  filter_upwards [h b, hs.positive, hs.limit.eventually (gt_mem_nhds zero_lt_one)]
    with i hi hd hd' hm
  exact (hi hm).trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_of_le_one (sq_nonneg _) (pow_le_one₀ hd.le hd'.le) hj) (by positivity))

theorem Separated.single_budget (ho : Separated S μ ν) (hs : Vanishing S)
    (h : MatchOddBelow k μ ν) : SingleBudget S k := by
  obtain ⟨C, hc, ht⟩ := h.single_bound
  have hd : Tendsto S.d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hs.limit, hs.positive⟩
  unfold Separated at ho
  have hh := ho.sqrt.mul_const (√2)
  rw [Real.sqrt_zero, zero_mul] at hh
  intro b
  filter_upwards [hd.eventually ht, hs.positive, hs.limit.eventually
    (gt_mem_nhds (by norm_num : (0 : ℝ) < 1/2)),
    hh.eventually (gt_mem_nhds (exp_pos (-(C^2*b)/(1/2)^2)))] with i hc' hi hi' hu hm
  have hle : |S.d i| ≤ 1 / 2 := (abs_of_pos hi).trans_le hi'.le
  have hμ (a : Row (S.m i)) :
      1 / 2 * fair (S.m i) a ≤ (records (S.m i) (S.d i)).population μ a := by
    revert a
    rw [hm]
    exact single_floor hle μ
  have hν (a : Row (S.m i)) :
      1 / 2 * fair (S.m i) a ≤ (records (S.m i) (S.d i)).population ν a := by
    revert a
    rw [hm]
    exact single_floor hle ν
  have hx := (ProbDist.panel_overlap_bound (S.N i) (fair_pos (S.m i)) hμ hν
    (by norm_num)).trans_lt hu
  rw [Real.exp_lt_exp, div_lt_div_iff_of_pos_right (by norm_num : (0 : ℝ) < (1/2)^2),
    neg_lt_neg_iff, hm, single_distance] at hx
  have he := mul_le_mul_of_nonneg_left (sq_le_sq.mpr (hc'.trans (le_abs_self _)))
    (Nat.cast_nonneg (α := ℝ) (S.N i))
  rw [mul_pow, ← pow_mul, mul_comm k 2, pow_mul, mul_left_comm] at he
  exact le_of_mul_le_mul_left (hx.le.trans he) (sq_pos_of_pos hc)

theorem MatchOddBelow.separate_single (h : MatchOddBelow k μ ν)
    (hk : Odd k) (hne : moment k μ ≠ moment k ν)
    (hs : Vanishing S) (hm : ∀ᶠ i in atTop, S.m i = 1) (hb : SingleBudget S k) :
    Separated S μ ν := by
  obtain ⟨c, hc, ht⟩ := h.single_discrepancy hk hne
  have hd : Tendsto S.d atTop (𝓝[>] 0) := tendsto_nhdsWithin_iff.mpr ⟨hs.limit, hs.positive⟩
  have hg : Tendsto (fun i => S.N i * (S.d i ^ 2) ^ k) atTop atTop :=
    tendsto_atTop.mpr fun b => (hm.and (hb b)).mono fun i hi => hi.2 hi.1
  apply ProbDist.panel_sufficient
    (P := fun i => (records (S.m i) (S.d i)).population μ)
    (Q := fun i => (records (S.m i) (S.d i)).population ν) (N := S.N)
  refine tendsto_atTop_mono' _ ?_ (hg.const_mul_atTop hc)
  filter_upwards [hd.eventually ht, hm] with i hi hm'
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (hi _ (by omega)) (by positivity)

end Rati.SLT.DiscountProbe.FreshPanel
