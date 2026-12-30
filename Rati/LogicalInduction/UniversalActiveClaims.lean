/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalRefreshLearn
import Rati.LogicalInduction.UniversalDecodeCube

/-!
# An exact threshold for reconstructing an identified forecast

Each world assigns nonzero payoffs to only finitely many coordinates.
The same one-price scan identifies all safe markets for every choice
of allowed sizes. A causal decoder exists exactly when those sizes
have a common upper bound. Without such a bound, every adaptive probe
and causal decoder fails on a constant safe target even with truthful
replies. In this family all information is static.
-/

namespace Rati.LogicalInduction.Universal.ActiveClaims

open Finset Dictionary

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set ℕ} {P Q : Market ℕ R}

/-- Independent payoffs in the unit cube, with finite support of size
at most one of the allowed natural numbers. -/
def stream (R : Type*) [Field R] [LinearOrder R] (S : Set ℕ) : WorldStream (ℕ → R) :=
  .const {w | (∀ j, |w j| ≤ 1) ∧ ∃ n ∈ S, ∃ F : Finset ℕ, F.card ≤ n ∧
    ∀ j ∉ F, w j = 0}

abbrev eval : (ℕ → R) → ℕ → R := id

/-- At least one claim may pay. -/
def Active (S : Set ℕ) : Prop := ∃ n ∈ S, 1 ≤ n

theorem zero (h : Active S) (i : ℕ) : (0 : ℕ → R) ∈ (stream R S).atDay i := by
  obtain ⟨n, hn, _⟩ := h
  exact ⟨by simp, n, hn, ∅, by simp, fun _ _ => rfl⟩

theorem live (h : Active S) (i : ℕ) : ((stream R S).atDay i).Nonempty :=
  ⟨_, zero h i⟩

theorem singleton (h : Active S) (i j : ℕ) : Pi.single j (1 : R) ∈ (stream R S).atDay i := by
  obtain ⟨n, hn, pos⟩ := h
  refine ⟨fun k => ?_, n, hn, {j}, by simpa, fun k hk => Pi.single_eq_of_ne ?_ _⟩
  · by_cases eq : k = j
    · simp [eq]
    simp [Pi.single_eq_of_ne eq]
  simpa using hk

/-- A holding of one unit of spread cannot hide a large individual
position. Test just the zero world and one single-claim world. -/
theorem readable (h : Active S) (i : ℕ) (q : Portfolio ℕ R)
    (width : Spread ((stream R S).atDay i) eval q 1) (j : ℕ) : |q j| ≤ 1 := by
  have low := width _ (zero h i) _ (singleton h i j)
  have high := width _ (singleton h i j) _ (zero h i)
  simp only [eval, id_eq, value_single_left, mul_one, value_zero_left] at low high
  rw [abs_le]
  constructor <;> linarith

theorem coordinate (S : Set ℕ) (i j : ℕ) :
    Spread ((stream R S).atDay i) eval (Finsupp.single j 1) 2 := by
  intro w hw v hv
  simp only [value_single, one_mul, eval, id_eq]
  linarith [(abs_le.mp (hw.1 j)).2, (abs_le.mp (hv.1 j)).1]

theorem activity {n : ℕ} (cap : ∀ k ∈ S, k ≤ n) :
    ActivityBound (stream R S) eval ((n : R) + 1) := by
  refine ⟨by positivity, fun i w hw F => ?_⟩
  obtain ⟨unit, k, hk, t, size, off⟩ := hw
  calc
    ∑ j ∈ F, |eval w j| = ∑ j ∈ F ∩ t, |eval w j| := by
      symm
      apply sum_subset inter_subset_left
      intro j hj out
      have ht : j ∉ t := fun h => out (mem_inter.mpr ⟨hj, h⟩)
      simp [eval, off j ht]
    _ ≤ ∑ _j ∈ F ∩ t, (1 : R) := sum_le_sum fun j _ => unit j
    _ = ((F ∩ t).card : R) := by simp
    _ ≤ (n : R) := by exact_mod_cast (card_le_card inter_subset_right).trans (size.trans (cap k hk))
    _ ≤ (n : R) + 1 := by simp

/-- Even though every world has finite support, any holding still
sees every possible restriction of an unrestricted cube world to its
own support when the allowed sizes are unbounded. -/
theorem restrict (large : ¬ BddAbove S) (q : Portfolio ℕ R)
    {w : ℕ → R} (hw : w ∈ ExactGap.cube R) :
    ∃ v ∈ (stream R S).atDay 0, value v q = value w q := by
  obtain ⟨n, hn, big⟩ : ∃ n ∈ S, q.support.card < n := by
    by_contra! small
    exact large ⟨q.support.card, fun _ h => small _ h⟩
  let v (j : ℕ) := if j ∈ q.support then w j else 0
  refine ⟨v, ⟨fun j => ?_, n, hn, q.support, big.le, fun j hj => ite_eq_right hj⟩,
    value_congr fun j hj => ite_eq_left hj⟩
  unfold v
  split
  · exact hw j
  simp

/-- Each of the constant signed targets stays safe on the union. -/
theorem target_safe (large : ¬ BddAbove S) (x : ℕ → Bool) :
    IsLogicalInductorStream (stream R S) eval Set.univ (ExactGap.target R x) := by
  apply li_of_centered (K := 3)
  rw [centered_floor_iff]
  intro q b low w hw
  refine centered_floor_iff.mp (ExactGap.target_center x 0) q b ?_ w hw.1
  intro v hv
  obtain ⟨z, hz, eq⟩ := restrict large q hv
  exact (low z hz).trans_eq eq

/-- Any adaptive observer, even with exact answers and use of the
current reply, can suffer an error of at least half every day. -/
theorem failure (large : ¬ BddAbove S) (observer : Probe ℕ R)
    (D : (ℕ → R) → Market ℕ R) (causal : Probe.Causal D) :
    ∃ P, IsLogicalInductorStream (stream R S) eval Set.univ P ∧
      ∀ i m, ∃ j ≥ m, 1 / 2 ≤ |P i j - D (observer.truthful P) i j| := by
  obtain ⟨x, bad⟩ := ExactGap.decoder_gap observer D causal
  exact ⟨_, target_safe large x, bad⟩

theorem no_decoder (large : ¬ BddAbove S) (observer : Probe ℕ R)
    (valid : observer.Valid) (D : (ℕ → R) → Market ℕ R) :
    ¬ observer.Decodes (stream R S) eval D := by
  intro learns
  obtain ⟨P, safe, bad⟩ := failure large observer D learns.1
  have same := (learns.2 P safe _ (valid.accepts P)).2
  obtain ⟨i, tested⟩ := same (1 / 8) (by norm_num)
  obtain ⟨j, _, wrong⟩ := bad i 0
  have claim := tested i le_rfl _ _ zero_le_two (coordinate S i j)
  rw [value_single, value_single, one_mul, one_mul] at claim
  linarith

variable [Archimedean R]

/-- With or without a uniform activity bound, the same schedule
identifies all safe markets in the infinite-transcript sense. -/
theorem identifies (h : Active S) :
    (Refresh.coordinates R).Identifies (stream R S) eval :=
  Refresh.identifies (live h) (fun j => ⟨0, 2, zero_le_two, coordinate S 0 j⟩)

/-- One explicit learner works for every bounded family of supports.
It need not know the bound. -/
theorem decodes_iff (h : Active S) :
    (Refresh.coordinates R).Decodes (stream R S) eval Refresh.table ↔ BddAbove S := by
  constructor
  · intro decoder
    by_contra large
    exact no_decoder large _ (Refresh.valid R) _ decoder
  rintro ⟨k, hk⟩
  exact Refresh.decodes (activity (fun _ hn => hk hn)) (readable h) (live h)

/-- The obstruction is intrinsic. Replacing both the observation
policy and the learning rule cannot improve the threshold. -/
theorem possible_iff (h : Active S) :
    (∃ observer : Probe ℕ R, observer.Valid ∧
      ∃ D, observer.Decodes (stream R S) eval D) ↔ BddAbove S := by
  constructor
  · rintro ⟨observer, valid, D, decoder⟩
    by_contra large
    exact no_decoder large observer valid D decoder
  exact fun bound => ⟨_, Refresh.valid R, _, (decodes_iff h).mpr bound⟩

end Rati.LogicalInduction.Universal.ActiveClaims
