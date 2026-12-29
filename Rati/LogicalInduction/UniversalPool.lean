/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFundingExact

/-!
# Learning from price experts by pooling their guarantees

Give each expert a prior share. Multiply that share every night by
the largest fraction that can carry the expert's new prices. Post
the weighted average. For each realized stream, a successful expert
contributes its prior share divided by its gross wealth cap to the
learner's reciprocal gross guarantee. The identity of a successful
expert and its guarantee are not inputs to the algorithm.
-/

namespace Rati.LogicalInduction.Universal

open Finset

variable {Φ World R ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Fintype ι]
  {W : WorldStream World} {eval : World → Φ → R}
  {P : ι → Market Φ R} {r u : ι → ℕ → R} {π s : ι → R} {j : ι}

/-- Average quotes in proportion to the remaining balances. -/
def pool (P : ι → Market Φ R) (u : ι → ℕ → R) : Market Φ R :=
  fun n x => (∑ j, u j n * P j n x) / (∑ j, u j n)

theorem pool_value (P : ι → Market Φ R) (u : ι → ℕ → R)
    (n : ℕ) (nn : ∀ j, 0 ≤ u j n) (q : Portfolio Φ R) (b : R) :
    (∑ j, u j n) * (value (pool P u n) q - b) =
      ∑ j, u j n * (value (P j n) q - b) := by
  have eq (x : Φ) : (∑ j, u j n) * pool P u n x = ∑ j, u j n * P j n x := by
    by_cases h : (∑ j, u j n) = 0
    · have zero := (sum_eq_zero_iff_of_nonneg (fun j _ => nn j)).mp h
      simp only [fun j => zero j (mem_univ j), zero_mul, sum_const_zero]
    exact mul_div_cancel₀ _ h
  simp only [mul_sub, sum_sub_distrib]
  congr 1
  · unfold value Finsupp.sum
    conv_lhs => rw [mul_sum]
    simp_rw [mul_left_comm (∑ j, u j n), eq, mul_sum]
    rw [sum_comm]
    exact sum_congr rfl fun j _ => sum_congr rfl fun _ _ => mul_left_comm ..
  exact sum_mul ..

/-- Guarantees add exactly, even if a failed expert's balance reaches zero. -/
theorem Funded.pool (cert : ∀ j, Funded W eval (P j) (u j) (s j)) :
    Funded W eval (Universal.pool P u) (fun i => ∑ j, u j i) (∑ j, s j) := by
  have nn (i) (j) := (cert j).nonneg i
  refine ⟨fun i => sum_nonneg fun j _ => nn i j, ?_, ?_⟩
  · intro i q b low
    rw [pool_value _ _ _ (nn _), pool_value _ _ _ (nn _)]
    exact sum_le_sum fun j _ => (cert j).carry _ _ _ low
  intro i q b low w hw
  rw [pool_value _ _ _ (nn _), sum_mul]
  exact sum_le_sum fun j _ => (cert j).settle _ _ _ low w hw

/-- Give each rule its initial share and discount using only completed
nights. No comparator or target capital appears in the rule. -/
def aggregate (P : ι → Market Φ R) (π : ι → R) (r : ι → ℕ → R) : Market Φ R :=
  pool P (fun j n => π j * balance (r j) n)

/-- Use zero credit for an expert with no guarantee. A positive
credit is the reciprocal of a gross wealth cap, including the initial
unit. Which experts earn credit can depend on the realized stream. -/
def Credit (W : WorldStream World) (eval : World → Φ → R) (M : Market Φ R) (a : R) : Prop :=
  0 ≤ a ∧ a ≤ 1 ∧ (0 < a → WealthAt W eval M 0 (1/a - 1))

theorem Credit.funded {M : Market Φ R} {a : R} {v : ℕ → R}
    (earned : Credit W eval M a) (ok : Admissible W eval M) (best : Rates W eval M v) :
    Funded W eval M (balance v) a := by
  rcases earned.1.eq_or_lt with eq | pos
  · subst a; exact best.funded_zero ok
  have one : 1 ≤ 1/a := by rw [le_div_iff₀ pos, one_mul]; exact earned.2.1
  simpa only [one_div, inv_inv] using best.funded ok one (earned.2.2 pos)

/-- A pathwise bound for the same aggregate against any assignment
of credits. The prices can depend on the observed stream. -/
theorem aggregate_wealth (ok : ∀ j, Admissible W eval (P j))
    (best : ∀ j, Rates W eval (P j) (r j)) (prior : ∀ j, 0 ≤ π j)
    (earned : ∀ j, Credit W eval (P j) (s j)) (pos : 0 < ∑ j, π j * s j) :
    WealthAt W eval (aggregate P π r) 0 ((∑ j, π j) / (∑ j, π j * s j) - 1) := by
  have cert := Funded.pool fun j => ((earned j).funded (ok j) (best j)).scale (prior j)
  have le : ∑ j, π j * s j ≤ ∑ j, π j :=
    sum_le_sum fun j _ => mul_le_of_le_one_right (prior j) (earned j).2.1
  simpa only [balance_zero, mul_one, aggregate] using cert.wealth pos (by simpa using le)

/-- With normalized priors, the gross overhead relative to any one
successful expert is at most the reciprocal of its prior share. -/
theorem aggregate_one (ok : ∀ j, Admissible W eval (P j))
    (best : ∀ j, Rates W eval (P j) (r j)) (prior : ∀ j, 0 ≤ π j)
    (total : ∑ j, π j = 1) (pj : 0 < π j) {G : R} (one : 1 ≤ G)
    (cap : WealthAt W eval (P j) 0 (G - 1)) :
    WealthAt W eval (aggregate P π r) 0 (G / π j - 1) := by
  classical
  let s := fun k => if k = j then 1/G else 0
  have hg := zero_lt_one.trans_le one
  have earned (k) : Credit W eval (P k) (s k) := by
    by_cases h : k = j
    · subst k
      simp only [s, ↓reduceIte]
      exact ⟨(one_div_pos.mpr hg).le, (div_le_one hg).mpr one,
        fun _ => by simpa only [one_div, inv_inv] using cap⟩
    simp [s, h, Credit]
  have eq : (∑ k, π k * s k) = π j / G := by
    simp [s, mul_ite, div_eq_mul_inv]
  have pos : 0 < ∑ k, π k * s k := eq.symm ▸ div_pos pj hg
  have h := aggregate_wealth ok best prior earned pos
  rwa [total, eq, one_div, inv_div] at h

end Rati.LogicalInduction.Universal
