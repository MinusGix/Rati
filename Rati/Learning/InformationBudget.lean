/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
import Rati.Learning.RefiningInformation

/-! # A budget for improvements of decisions

A different decision problem can be selected at each transition.
For a fixed prior the total squared gains are bounded by half the
remaining entropy. If even the prior can change, use the squared
deficiencies instead, paying a factor from a reference prior.
-/

noncomputable section
namespace Rati.Learning.Channel
open Rati.Math Set Filter
open scoped Topology

variable {Θ : Type*} [Fintype Θ] [Nonempty Θ]
  {I : ℕ → Type*} [∀ n, Fintype (I n)] [∀ n, Nonempty (I n)]
  {K : ∀ n, Channel Θ (I n) ℝ} {π : ProbDist Θ ℝ} {c ε : ℝ} {n m : ℕ}

omit [Fintype Θ] [Nonempty Θ] [∀ n, Nonempty (I n)] in
theorem Refining.subsequence (h : Refining K) {s : ℕ → ℕ} (hs : Monotone s) :
    Refining (fun i => K (s i)) := fun _ _ hi => h (hs hi)

omit [Nonempty Θ] [∀ n, Nonempty (I n)] in
theorem Refining.gain_budget (h : Refining K) (π : ProbDist Θ ℝ) (s : Finset ℕ) :
    (∑ n ∈ s, (mutualInfo π (K (n + 1)) - mutualInfo π (K n))) ≤
      infoLimit π K - mutualInfo π (K 0) := by
  have he := h.info_series π
  exact (he.summable.sum_le_tsum s (fun n _ =>
    sub_nonneg.mpr (h.info_mono π (Nat.le_succ n)))).trans_eq he.tsum_eq

variable {A : ℕ → Type*} [∀ n, Fintype (A n)] [∀ n, Nonempty (A n)]
    {u : ∀ n, Θ → A n → ℝ}

omit [Nonempty Θ] [∀ n, Nonempty (I n)] in
theorem Refining.bayes_budget (h : Refining K) (π : ProbDist Θ ℝ) (hu : ∀ n, UnitPayoff (u n))
    (s : Finset ℕ) :
    2 * (∑ n ∈ s, ((K (n + 1)).bayesValue π (u n) - (K n).bayesValue π (u n)) ^ 2) ≤
      infoLimit π K - mutualInfo π (K 0) := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun n _ =>
    (h (Nat.le_succ n)).bayes_sq_le_info π (hu n))).trans (h.gain_budget π s)

theorem Refining.deficiency_budget (h : Refining K) (hc : 0 < c) (hp : ∀ θ, c ≤ π θ)
    (s : Finset ℕ) :
    2 * c * (∑ n ∈ s, (K n).deficiency (K (n + 1)) ^ 2) ≤
      infoLimit π K - mutualInfo π (K 0) := by
  rw [Finset.mul_sum]
  exact (Finset.sum_le_sum (fun n _ =>
    (h (Nat.le_succ n)).deficiency_sq_le_info hc hp)).trans (h.gain_budget π s)

omit [Nonempty Θ] [∀ n, Nonempty (I n)] in
theorem Refining.count_gains (h : Refining K) (π : ProbDist Θ ℝ) (hu : ∀ n, UnitPayoff (u n))
    {s : Finset ℕ} (he : 0 ≤ ε)
    (hs : ∀ n ∈ s, ε ≤ (K (n + 1)).bayesValue π (u n) - (K n).bayesValue π (u n)) :
    2 * s.card * ε ^ 2 ≤ entropy π := by
  have ht := h.bayes_budget π hu s
  have hg := Finset.sum_le_sum (s := s) fun n hn => pow_le_pow_left₀ he (hs n hn) 2
  rw [Finset.sum_const, nsmul_eq_mul] at hg
  rw [mul_assoc]
  exact (mul_le_mul_of_nonneg_left hg zero_le_two).trans
    (ht.trans ((sub_le_self _ (mutualInfo_nonneg π _)).trans (infoLimit_le π K)))

theorem Refining.count_improvements (h : Refining K) (hc : 0 < c) (hp : ∀ θ, c ≤ π θ)
    {s : Finset ℕ} (he : 0 ≤ ε) (hs : ∀ n ∈ s, ε ≤ (K n).deficiency (K (n + 1))) :
    2 * c * (s.card * ε ^ 2) ≤ entropy π := by
  have ht := h.deficiency_budget hc hp s
  have hg := Finset.sum_le_sum (s := s) fun n hn => pow_le_pow_left₀ he (hs n hn) 2
  rw [Finset.sum_const, nsmul_eq_mul] at hg
  exact (mul_le_mul_of_nonneg_left hg (mul_pos two_pos hc).le).trans
    (ht.trans ((sub_le_self _ (mutualInfo_nonneg π _)).trans (infoLimit_le π K)))

theorem Refining.summable_sq (h : Refining K) :
    Summable (fun n => (K n).deficiency (K (n + 1)) ^ 2) := by
  let p : ProbDist Θ ℝ := ProbDist.uniform
  have hp (θ : Θ) : 0 < p θ := by simp only [p, ProbDist.uniform_apply]; positivity
  have hc := min_prior_pos hp
  apply summable_of_sum_range_le (c := (infoLimit p K - mutualInfo p (K 0)) /
    (2 * finMin p.prob)) (fun n => sq_nonneg _)
  intro n
  rw [le_div_iff₀ (mul_pos two_pos hc), mul_comm]
  exact h.deficiency_budget hc (finMin_le p.prob) _

end Rati.Learning.Channel
