/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Learning.TwoStateSeed

/-!
# Exact loss with an odd number of equiprobable seed values

A uniform n-sided draw allows the grid 0, 1/n, ..., 1. The
rounding guarantee works for every positive n. When n is odd,
the gap straddling one half gives the matching lower bound.
-/

noncomputable section
namespace Rati.Learning.Channel.TwoState.Storage
open Set Rati.Math

variable {Ω : Type*} [Fintype Ω] [Nonempty Ω]

def gridBudget (n : ℕ) (hn : 0 < n) : Budget where
  r := (n + 1 : ℝ) / (2 * n)
  half := by
    rw [le_div_iff₀ (by positivity : 0 < 2 * (n : ℝ))]
    linarith
  one := by
    rw [div_le_one (by positivity : 0 < 2 * (n : ℝ))]
    linarith only [show (1 : ℝ) ≤ n by exact_mod_cast hn]

def grid (n : ℕ) : Set ℝ := {q | ∃ j : ℕ, j ≤ n ∧ j / (n : ℝ) = q}

theorem uniform_biases :
    biases (ProbDist.uniform (α := Ω) (R := ℝ)) = grid (Fintype.card Ω) := by
  ext q
  have e (S : Finset Ω) : ∑ i ∈ S, (ProbDist.uniform (R := ℝ)) i =
      S.card / (Fintype.card Ω : ℝ) := by
    simp [div_eq_mul_inv]
  constructor
  · rintro ⟨S, rfl⟩
    exact ⟨S.card, Finset.card_le_univ S, (e S).symm⟩
  rintro ⟨j, h, rfl⟩
  obtain ⟨S, _, a⟩ := Finset.exists_subset_card_eq
    (show j ≤ (Finset.univ : Finset Ω).card by simpa using h)
  exact ⟨S, by rw [e, a]⟩

theorem grid_rounds {n : ℕ} (hn : 0 < n) : (gridBudget n hn).Rounds (grid n) := by
  intro p hp
  let x := (n + 1 : ℝ) * p
  have f : 0 ≤ x := mul_nonneg (by positivity) hp.1
  have g : x ≤ (n : ℝ) + 1 := mul_le_of_le_one_right (by positivity) hp.2
  let j := min n ⌊x⌋₊
  have h : j ≤ n := min_le_left _ _
  have a : (j : ℝ) ≤ x := (Nat.cast_le.mpr (min_le_right n ⌊x⌋₊)).trans (Nat.floor_le f)
  have c : x ≤ (j : ℝ) + 1 := by
    rw [show (j : ℝ) = min (n : ℝ) (⌊x⌋₊ : ℝ) by simp [j]]
    rcases le_total (n : ℝ) ⌊x⌋₊ with e | e
    · rwa [min_eq_left e]
    rw [min_eq_right e]
    exact (Nat.lt_floor_add_one _).le
  refine ⟨j / (n : ℝ), ⟨j, h, rfl⟩,
    ⟨by positivity, (div_le_one (by positivity : 0 < (n : ℝ))).mpr (by exact_mod_cast h)⟩,
    ?_, ?_⟩
  · change _ ≤ 2 * (((n : ℝ) + 1) / (2 * n)) * p
    unfold x at a
    field_simp
    linarith only [a]
  change _ ≤ 2 * (((n : ℝ) + 1) / (2 * n)) * (1 - p)
  unfold x at c
  field_simp
  linarith only [c]

theorem grid_avoids {n : ℕ} (hn : 0 < n) (h : Odd n) : grid n ⊆ (gridBudget n hn).allowed := by
  rintro q ⟨j, _, rfl⟩
  change (j : ℝ) / n ≤ 1 - (n + 1 : ℝ) / (2 * n) ∨ (n + 1 : ℝ) / (2 * n) ≤ (j : ℝ) / n
  obtain ⟨a, ha⟩ := h
  have g : 2 * j + 1 ≤ n ∨ n + 1 ≤ 2 * j := by omega
  rcases g with e | e
  · left
    have u : 2 * (j : ℝ) + 1 ≤ n := by exact_mod_cast e
    field_simp
    linarith only [u]
  right
  have u : (n : ℝ) + 1 ≤ 2 * j := by exact_mod_cast e
  field_simp
  linarith only [u]

theorem uniform_bound (Ω : Type*) [Fintype Ω] [Nonempty Ω] {Y : Type*}
    [Fintype Y] [Nonempty Y] (K : Channel Bool Y ℝ) (k : ℕ) :
    ∃ G : Channel Y (Fin (k + 1)) ℝ, Seeded (ProbDist.uniform (α := Ω)) G ∧
      (G.comp K).deficiency K ≤ (gridBudget (Fintype.card Ω) Fintype.card_pos).value k := by
  have h := grid_rounds (Fintype.card_pos (α := Ω))
  rw [← uniform_biases] at h
  obtain ⟨G, a, e⟩ := Budget.achieve K _ k h
  exact ⟨G, seeded_of_uses _ a, e⟩

/-- For odd n one independent uniform draw is enough to attain
the sharp guarantee with r = (n+1)/(2n). -/
theorem odd_iff (h : Odd (Fintype.card Ω)) (k : ℕ) (ε : ℝ) :
    (∀ (Y : Type) [Fintype Y] [Nonempty Y] (K : Channel Bool Y ℝ),
      ∃ G : Channel Y (Fin (k + 1)) ℝ, Seeded (ProbDist.uniform (α := Ω)) G ∧
        (G.comp K).deficiency K ≤ ε) ↔
      (gridBudget (Fintype.card Ω) Fintype.card_pos).value k ≤ ε := by
  rw [Budget.value_eq]
  apply seeded_iff
  · rw [uniform_biases]
    exact grid_rounds _
  rw [uniform_biases]
  exact grid_avoids _ h

end Rati.Learning.Channel.TwoState.Storage
