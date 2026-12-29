/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import RatiSLT.PopulationLists

/-! # Testing every pair does not give one estimator for everyone

Here each person supplies two actions and the panel grows fast
enough to distinguish every fixed pair of populations. Even a
dense countable list admits exact pointwise recovery, although
the third moment has no uniform estimator on that same list.
-/

noncomputable section
namespace Rati.SLT.DiscountProbe.FreshPanel
open Rati.Learning MeasureTheory ProbabilityTheory Set Filter BinaryEvidence
open LawFamily
open scoped ENNReal Topology
open Real

variable {m k j : ℕ} {d : ℝ} {μ ν : Population}
open Experiments
variable {S : Schedule} {D : Type*} [MetricSpace D]
    {F : Population → D} {R : Rule S.Data D}

def twoActions : Schedule where
  m _ := 2
  N n := (n+1)^n
  d n := 1 / (n+1 : ℝ)

theorem twoActions_vanish : Vanishing twoActions :=
  ⟨Eventually.of_forall fun n => by change 0 < 1 / (n+1 : ℝ); positivity,
    tendsto_one_div_add_atTop_nhds_zero_nat⟩

theorem twoActions_length : ∀ᶠ i in atTop, 2 ≤ twoActions.m i :=
  Eventually.of_forall fun _ => le_rfl

theorem twoActions_enough (k : ℕ) : Enough twoActions k := by
  rw [enough_iff]
  constructor
  · refine tendsto_atTop_mono' _ ?_ (tendsto_id (α := ℕ))
    filter_upwards [eventually_ge_atTop 1] with n hn
    exact le_trans (Nat.le_succ n) (le_self_pow₀ (by omega) (by omega))
  refine tendsto_atTop_mono' _ ?_ (tendsto_natCast_atTop_atTop (R := ℝ))
  filter_upwards [eventually_ge_atTop (2*k+1)] with n hn
  change (n : ℝ) ≤ ((↑((n+1)^n : ℕ) : ℝ) * info 2 (1 / (n+1 : ℝ)) ^ k)
  push_cast
  let x := (n : ℝ) + 1
  have hx : 1 ≤ x := by unfold x; simp
  have hp : 0 < x := zero_lt_one.trans_le hx
  calc
    (n : ℝ) ≤ x := by unfold x; simp
    _ = x ^ (2*k+1) * ((1 / x) ^ 2) ^ k := by
      rw [pow_succ, ← pow_mul, one_div, inv_pow, mul_right_comm, mul_inv_cancel₀
        (pow_ne_zero _ hp.ne'), one_mul]
    _ ≤ _ := mul_le_mul (pow_le_pow_right₀ hx hn)
      (pow_le_pow_left₀ (by positivity) (le_mul_of_one_le_left (by positivity)
        (by norm_num : (1 : ℝ) ≤ ↑(2 : ℕ))) k) (by positivity) (by positivity)

theorem twoActions_pair (hne : μ ≠ ν) : Separated twoActions μ ν := by
  obtain ⟨k, hk, ha, he⟩ := first_difference hne
  exact ha.separated hk he twoActions_vanish twoActions_length (twoActions_enough k)

theorem twoActions_list (e : ℕ → Population) :
    ∃ R, Exact (fun i n => twoActions.experiments i (e n)) e R :=
  exact_population_list e twoActions_vanish twoActions_length fun j _ => twoActions_enough j

theorem twoActions_criterion (hf : Continuous F) :
    (∃ R, Consistent twoActions.experiments F R) ↔
      ∀ μ ν, MatchBelow 3 μ ν → F μ = F ν := by
  rw [consistent_iff_available twoActions_vanish hf]
  apply fromMoments_iff (fun h hj => h.lower hj)
  · exact fun j _ hj => ⟨Eventually.of_forall fun _ => Nat.le_of_lt_succ hj, twoActions_enough j⟩
  intro h
  obtain ⟨i, hi⟩ := h.1.exists
  exact (by decide : ¬ 3 ≤ 2) hi

theorem twoActions_third :
    ¬ ∃ R, Consistent twoActions.experiments (moment 3) R := by
  obtain ⟨μ, ν, ha, he⟩ := moment_pair (by decide : 0 < 3)
  exact fun h => he ((twoActions_criterion (continuous_moment 3)).mp h μ ν ha)

/-- One and the same dense list exhibits the pointwise versus
uniform distinction. Exact recovery refers to the population. -/
theorem twoActions_dense_list :
    ∃ e : ℕ → Population, DenseRange e ∧
      (∃ R, Exact (fun i n => twoActions.experiments i (e n)) e R) ∧
      ¬ Estimable (fun i n => twoActions.experiments i (e n)) (moment 3 ∘ e) := by
  have : Nonempty Population := ⟨neutral⟩
  obtain ⟨e, he⟩ := TopologicalSpace.exists_dense_seq Population
  refine ⟨e, he, twoActions_list e, fun hu => ?_⟩
  obtain ⟨R, h⟩ := (dense_list_iff (S := twoActions) he (continuous_moment 3)).mp hu
  exact twoActions_third ⟨R, h.consistent⟩

end Rati.SLT.DiscountProbe.FreshPanel
