/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchEndpointSharpFinite

/-!
# The worst rational wealth bound is open at every finite rank

Multiply the singleton feasibility set by `5^d` by allowing `d` errors
against an online predictor. The predictor follows the chosen path until
the first error, then repeats the last observed bit. Taking the path of
perfect squares gives one family of exact rank `d` ruling out every
rational budget at or below `6 · 5^d`, even with a primitive recursive
predictor. By contrast, `turns_iff` attains this budget at equality.

At positive rank the example can omit the central path. Every member then
eventually becomes constant. Every finite subfamily can be financed at the
endpoint but the whole family cannot.
-/

namespace Rati.LogicalInduction.Branching.Odds

variable {d : ℕ} {G : ℚ}

namespace Endpoint

/-- A strict improvement is possible exactly when run lengths are bounded. -/
theorem family_below_iff (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] (x : Path) (d : ℕ) :
    (∃ G < (6:R)*5^d, Finance (family x d) G) ↔ ¬ LongRuns x := by
  rw [← below_iff R x]
  have pos : (0:R) < 5^d := by positivity
  constructor
  · rintro ⟨G, lt, h⟩
    exact ⟨_, (div_lt_iff₀ pos).mpr lt, deflate h⟩
  · rintro ⟨G, lt, h⟩
    exact ⟨_, mul_lt_mul_of_pos_right lt pos, inflate d h⟩

/-- Over the rationals, unbounded runs allow equality exactly when the
central path eventually stays at one bit. -/
theorem family_endpoint_iff (x : Path) (d : ℕ) :
    Finance (family x d) ((6:ℚ)*5^d) ↔ ¬ LongRuns x ∨ EventuallyConstant x := by
  rw [family_iff, mul_div_cancel_right₀ _ (by positivity), singleton_iff]

/-- This single family witnesses sharpness for all rational budgets at rank `d`. -/
theorem squares_family_iff :
    Finance (family squares d) G ↔ 6*5^d < G := by
  constructor
  · intro h
    by_contra! le
    rcases (family_endpoint_iff squares d).mp (h.mono le) with short | constant
    · exact short squares_runs
    · exact squares_not_constant constant
  · intro lt
    obtain ⟨B, small, all⟩ := worst_strict_iff.mpr lt
    exact (all _ (rank_upper squares d)).mono small.le

/-- Removing the path of squares preserves the obstruction at every positive rank. -/
theorem squares_deviations_iff (hd : 0 < d) :
    Finance (deviations squares d) G ↔ 6*5^d < G := by
  rw [deviations_iff hd, squares_family_iff]

/-- Even when every path is eventually constant, checking every finite
subfamily fails to decide feasibility of the exact rational budget. -/
theorem finite_obstruction (hd : 0 < d) :
    ∃ S : Set Path, Splits S d ∧ ¬ Splits S (d+1) ∧
      (∀ y ∈ S, EventuallyConstant y ∧ Primrec y) ∧
      (∃ g : List Bool → Bool, Primrec g ∧ ∀ y ∈ S, ∀ n, errors (Effective.drive g) y n ≤ d) ∧
      (∀ T ⊆ S, T.Finite → Finance T ((6:ℚ)*5^d)) ∧ ¬ Finance S ((6:ℚ)*5^d) := by
  obtain ⟨lo, hi⟩ := deviations_rank squares hd
  exact ⟨deviations squares d, lo, hi,
    fun _ h => ⟨deviations_constant h, deviations_primrec h⟩,
    ⟨_, program_primrec squares_primrec, fun _ h => h.1⟩,
    fun _ sub => deviations_finite ℚ sub,
    fun h => (lt_irrefl _) ((squares_deviations_iff hd).mp h)⟩

end Endpoint

/-- The universal rational budget strictly exceeds `6 · 5^d`. This differs
from `worst_iff` over fields with suprema precisely at equality. -/
theorem worst_rat_iff :
    (∀ S, ¬ Splits S (d+1) → Finance S G) ↔ 6*5^d < G := by
  constructor
  · intro all
    exact Endpoint.squares_family_iff.mp (all _ (Endpoint.rank_upper _ _))
  · intro lt S rank
    obtain ⟨B, small, all⟩ := worst_strict_iff.mpr lt
    exact (all S rank).mono small.le

/-- Restricting to families with a primitive recursive prediction program
does not change the worst-case threshold. The financing rule itself still
has no computability requirement. -/
theorem worst_rat_primrec_iff :
    (∀ S : Set Path, (∃ g : List Bool → Bool, Primrec g ∧
      ∀ y ∈ S, ∀ n, errors (Effective.drive g) y n ≤ d) → Finance S G) ↔ 6*5^d < G := by
  constructor
  · intro all
    apply Endpoint.squares_family_iff.mp
    exact all _ ⟨_, Endpoint.program_primrec Endpoint.squares_primrec, fun _ h => h⟩
  · rintro lt S ⟨g, _, fit⟩
    exact worst_rat_iff.mpr lt S (mistakes_iff.mp ⟨_, Effective.drive_online g, fit⟩)

end Rati.LogicalInduction.Branching.Odds
