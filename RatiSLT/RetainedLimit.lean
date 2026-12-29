/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.RetainedBudget

/-!
# Earlier replies do not lower the evidence requirement

A missing order has finite total weighted contribution, even
when a few very long records occur on weak links. If every order
with divergent weight agrees, the sum of the weighted Hellinger
deficits is finite. This obstructs every local policy with feedback.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence LawFamily
open Experiments Real
open scoped ENNReal Topology

open BinaryLink

variable {S : Schedule} {Y : ℕ → Type*} [∀ i, Fintype (Y i)]
    {L : Links S Y} {k j : ℕ} {μ ν : Population}

private def loss (S : Schedule) (L : Links S Y) (μ ν : Population) (i : ℕ) :=
  BinaryLink.total (L i) * (1 - affinity (S.m i) (S.d i) μ ν)

private theorem loss_nonneg (S : Schedule) (L : Links S Y) (μ ν : Population) (i : ℕ) :
    0 ≤ loss S L μ ν i :=
  mul_nonneg (total_nonneg _) (sub_nonneg.mpr (bhattacharyya_le_one _ _))

private theorem loss_bound {C : ℝ} {i : ℕ} (hk : 0 < k) (hw : S.m i = 0 ∨ width k ≤ S.m i)
    (h : -log (affinity (S.m i) (S.d i) μ ν) ≤ C * info (S.m i) (S.d i) ^ k) :
    loss S L μ ν i ≤ max 1 C * linkWeight S L k i := by
  have hp := record_affinity_positive (S.m i) (S.d i) μ ν
  have hh := Real.log_le_sub_one_of_pos hp
  rw [loss, linkWeight]
  split
  · rw [mul_left_comm]
    apply mul_le_mul_of_nonneg_left _ (total_nonneg _)
    rcases le_total (info (S.m i) (S.d i)) 1 with hi | hi
    · rw [min_eq_right hi]
      have hn : 0 ≤ info (S.m i) (S.d i) := by unfold info; positivity
      linarith only [h, hh, mul_le_mul_of_nonneg_right (le_max_right 1 C)
        (pow_nonneg hn k)]
    rw [min_eq_left hi, one_pow, mul_one]
    exact (sub_le_self _ hp.le).trans (le_max_left _ _)
  rename_i hn
  have hm := hw.resolve_right hn
  simp only [hm, info, Nat.cast_zero, zero_mul, zero_pow hk.ne', mul_zero] at h
  rw [mul_zero]
  apply mul_nonpos_of_nonneg_of_nonpos (total_nonneg _)
  rw [hm]
  linarith only [h, Real.log_le_sub_one_of_pos (record_affinity_positive 0 (S.d i) μ ν)]

private theorem loss_single (hs : Vanishing S)
    (he : ∀ j, 0 < j → RetainedOrder S L j → moment j μ = moment j ν) :
    Summable (fun i => if S.m i = 1 then loss S L μ ν i else 0) := by
  by_cases hn : ∃ j, Odd j ∧ moment j μ ≠ moment j ν
  · obtain ⟨j, hj, ha, hd⟩ := first_odd_difference hn
    have hh : Summable (linkWeight S L j) := by
      by_contra h
      exact hd (he j hj.pos h)
    obtain ⟨C, _, ht⟩ := ha.single_log
    refine Summable.of_norm_bounded_eventually_nat (hh.mul_left (max 1 C)) ?_
    filter_upwards [hs.right.eventually ht] with i hi
    split
    · rename_i hm
      rw [Real.norm_of_nonneg (loss_nonneg _ _ _ _ _)]
      apply loss_bound hj.pos (Or.inr (by rw [width_odd hj, hm]))
      rwa [hm]
    rw [norm_zero]
    exact mul_nonneg (le_max_of_le_left zero_le_one) (linkWeight_nonneg _ _ _ _)
  push Not at hn
  refine (summable_zero (α := ℝ)).congr_atTop ?_
  filter_upwards [hs.positive] with i hi
  split
  · rename_i hm
    rw [loss, hm, affinity, one_action_eq hn hi.ne', Coding.affinity_self, sub_self, mul_zero]
  rfl

theorem summable_link_deficit (hs : Vanishing S)
    (he : ∀ j, 0 < j → RetainedOrder S L j → moment j μ = moment j ν) :
    Summable (fun i => BinaryLink.total (L i) * (1 - affinity (S.m i) (S.d i) μ ν)) := by
  by_cases hn : μ = ν
  · subst ν
    simp [affinity, Coding.affinity_self]
  obtain ⟨k, hk, ha, hd⟩ := first_difference hn
  have hh : Summable (linkWeight S L k) := by
    by_contra h
    exact hd (he k hk h)
  have ho : Summable (fun i => if S.m i = 1 then 0 else loss S L μ ν i) := by
    obtain ⟨C, _, ht⟩ := ha.log_bound hk
    refine Summable.of_norm_bounded_eventually_nat (hh.mul_left (max 1 C)) ?_
    filter_upwards [hs.right.eventually ht] with i hi
    split
    · rw [norm_zero]
      exact mul_nonneg (le_max_of_le_left zero_le_one) (linkWeight_nonneg _ _ _ _)
    rw [Real.norm_of_nonneg (loss_nonneg _ _ _ _ _)]
    exact loss_bound hk (by have := width_le_two k; omega) (hi _)
  exact ((loss_single hs he).add ho).congr fun i => by split <;> simp [loss]

variable {P : Sequence Population (History (Outputs S.N Y))}

theorem retained_pair_requires (hs : Vanishing S)
    (h : ∀ n, Causal L S.individual n (P n))
    (ht : Tendsto (fun n => 1 - tvDist (P n μ) (P n ν)) atTop (𝓝 0)) :
    ∃ j, 0 < j ∧ RetainedOrder S L j ∧ moment j μ ≠ moment j ν := by
  by_contra! he
  exact Causal.requires h (fun _ _ => record_positive _ _ _)
    (fun _ => record_affinity_positive _ _ _ _) ht (summable_link_deficit hs he)

theorem from_retained_separation {D : Type*} {F : Population → D} (hs : Vanishing S)
    (h : ∀ n, Causal L S.individual n (P n)) (hf : Separates P F) :
    FromMoments (RetainedOrder S L) F := by
  intro μ ν he
  by_contra hn
  obtain ⟨j, hj, hp, hd⟩ := retained_pair_requires hs h (hf μ ν hn)
  exact hd (he j hj hp)

theorem from_history {D : Type*} [MetricSpace D] {F : Population → D}
    (hs : Vanishing S) (h : WithHistory L S.individual F) :
    FromMoments (RetainedOrder S L) F := by
  obtain ⟨_, _, hc, hd⟩ := h
  exact from_retained_separation hs hc fun _ _ hn => hd.separates (dist_pos.mpr hn)

/-- The same pair-specific lower bound works even if the horizon
and policy are chosen afresh at each evaluation. -/
theorem retained_overlap (hs : Vanishing S)
    (he : ∀ j, 0 < j → RetainedOrder S L j → moment j μ = moment j ν) :
    ∃ c > 0, ∀ (n : ℕ) (P : Population → ProbDist (History (Outputs S.N Y) n) ℝ),
      Causal L S.individual n P → c ≤ 1 - tvDist (P μ) (P ν) :=
  history_overlap (p := S.individual) (x := μ) (y := ν)
    (fun _ _ => record_positive _ _ _) (fun _ => record_affinity_positive _ _ _ _)
    (summable_link_deficit hs he)

end Rati.SLT.DiscountProbe.FreshPanel
