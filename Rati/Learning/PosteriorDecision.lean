/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.Payoff
import Rati.Learning.BayesReverse

/-! # Posterior decisions and regret with ties

Use the full set of maximizing actions. Knowing the state has zero
additional decision value precisely when all states with positive
posterior mass have at least one common optimum.
-/

noncomputable section
namespace Rati.Learning.ProbDist

theorem exists_pos {Θ : Type*} [Fintype Θ] (π : ProbDist Θ ℝ) : ∃ i, 0 < π i := by
  by_contra! he
  have hz := π.sum_eq_one
  simp only [fun i => (he i).antisymm (π.nonneg i), Finset.sum_const_zero] at hz
  exact zero_ne_one hz

end Rati.Learning.ProbDist

namespace Rati.Learning.Channel
open Rati.Math Filter Set
open scoped Topology

variable {Θ Y A : Type*} [Fintype Θ] [Fintype Y] [Fintype A] [Nonempty A]
  {π : ProbDist Θ ℝ} {K : Channel Θ Y ℝ} {u : Θ → A → ℝ}
  {p : Θ → ℝ} {a : A}

def stateOptimal (u : Θ → A → ℝ) (i : Θ) (a : A) := ∀ b, u i b ≤ u i a

def posteriorScore (p : Θ → ℝ) (u : Θ → A → ℝ) (a : A) := ∑ i, p i * u i a

def posteriorOptimal (p : Θ → ℝ) (u : Θ → A → ℝ) (a : A) :=
  ∀ b, posteriorScore p u b ≤ posteriorScore p u a

def informedValue (p : Θ → ℝ) (u : Θ → A → ℝ) := ∑ i, p i * finMax (u i)

def posteriorValue (p : Θ → ℝ) (u : Θ → A → ℝ) := finMax (posteriorScore p u)

def decisionLoss (p : Θ → ℝ) (u : Θ → A → ℝ) := informedValue p u - posteriorValue p u

def bayesAction (p : Θ → ℝ) (u : Θ → A → ℝ) := (finMax_exists (posteriorScore p u)).choose

theorem bayesAction_optimal (p : Θ → ℝ) (u : Θ → A → ℝ) :
    posteriorOptimal p u (bayesAction p u) :=
  fun b => (le_finMax _ b).trans_eq (finMax_exists _).choose_spec

theorem posteriorOptimal.eq_value (h : posteriorOptimal p u a) :
    posteriorScore p u a = posteriorValue p u :=
  (le_finMax _ a).antisymm (finMax_le_iff.mpr h)

theorem decisionLoss_eq (h : posteriorOptimal p u a) :
    decisionLoss p u = ∑ i, p i * (finMax (u i) - u i a) := by
  rw [decisionLoss, ← h.eq_value, informedValue, posteriorScore, ← Finset.sum_sub_distrib]
  simp only [mul_sub]

theorem decisionLoss_nonneg (hp : ∀ i, 0 ≤ p i) (u : Θ → A → ℝ) : 0 ≤ decisionLoss p u := by
  rw [decisionLoss_eq (bayesAction_optimal p u)]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (hp _) (sub_nonneg.mpr (le_finMax _ _))

theorem optimal_of_loss_zero (hp : ∀ i, 0 ≤ p i) (ha : posteriorOptimal p u a)
    (hz : decisionLoss p u = 0) {i : Θ} (hi : 0 < p i) : stateOptimal u i a := by
  rw [decisionLoss_eq ha] at hz
  have h := (Finset.sum_eq_zero_iff_of_nonneg (fun j _ =>
    mul_nonneg (hp j) (sub_nonneg.mpr (le_finMax (u j) a)))).mp hz i (Finset.mem_univ _)
  have he := sub_eq_zero.mp ((mul_eq_zero.mp h).resolve_left hi.ne')
  exact fun b => (le_finMax _ b).trans_eq he

theorem decisionLoss_zero_iff (hp : ∀ i, 0 ≤ p i) :
    decisionLoss p u = 0 ↔ ∃ b, ∀ i, 0 < p i → stateOptimal u i b := by
  refine ⟨fun he => ⟨_, fun _ hi =>
    optimal_of_loss_zero hp (bayesAction_optimal p u) he hi⟩, ?_⟩
  rintro ⟨b, hb⟩
  apply le_antisymm _ (decisionLoss_nonneg hp u)
  apply sub_nonpos.mpr
  refine le_trans ?_ (le_finMax (posteriorScore p u) b)
  refine Finset.sum_le_sum fun i _ => ?_
  rcases (hp i).eq_or_lt with h|h
  · rw [← h, zero_mul, zero_mul]
  exact mul_le_mul_of_nonneg_left (finMax_le_iff.mpr (hb i h)) h.le

theorem decisionLoss_le_one (π : ProbDist Θ ℝ) (hu : UnitPayoff u) :
    decisionLoss π.prob u ≤ 1 := by
  rw [decisionLoss_eq (bayesAction_optimal π.prob u)]
  refine le_trans (Finset.sum_le_sum (g := π.prob) fun i _ => ?_) π.sum_eq_one.le
  exact mul_le_of_le_one_right (π.nonneg _)
    ((sub_le_self _ (hu _ _).1).trans (finMax_le_iff.mpr fun b => (hu i b).2))

omit [Fintype A] [Nonempty A] in
theorem posteriorScore_continuous (u : Θ → A → ℝ) (a : A) :
    Continuous (fun p => posteriorScore p u a) := by
  unfold posteriorScore
  fun_prop

theorem decisionLoss_continuous (u : Θ → A → ℝ) :
    Continuous (fun p => decisionLoss p u) := by
  refine Continuous.sub ?_ (Continuous.finset_sup'_apply Finset.univ_nonempty
    (fun a _ => posteriorScore_continuous u a))
  change Continuous (fun p : Θ → ℝ => ∑ i, p i * finMax (u i))
  fun_prop

omit [Fintype A] [Nonempty A] in
/-- A strict gap in the limiting posterior excludes a suboptimal
action eventually. No assumption of a unique optimal action. -/
theorem posteriorOptimal_eventually [Finite A] {q : ℕ → Θ → ℝ} (ht : Tendsto q atTop (𝓝 p))
    (u : Θ → A → ℝ) :
    ∀ᶠ n in atTop, ∀ b, posteriorOptimal (q n) u b → posteriorOptimal p u b := by
  refine eventually_all.mpr fun b => ?_
  by_cases h : posteriorOptimal p u b
  · exact Eventually.of_forall fun _ _ => h
  unfold posteriorOptimal at h
  push Not at h
  obtain ⟨a, ha⟩ := h
  have he (c : A) := (posteriorScore_continuous u c).continuousAt.tendsto.comp ht
  filter_upwards [((he a).sub (he b)).eventually (lt_mem_nhds (sub_pos.mpr ha))] with n hn h
  exact ((sub_pos.mp hn).not_ge (h a)).elim

end Rati.Learning.Channel
