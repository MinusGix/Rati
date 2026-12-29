/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalInterior
import Rati.LogicalInduction.BranchDiscount

/-!
# A causal pool of price rules with a reciprocal wealth guarantee

Each morning the learner sees the latest expert quotes. It replaces
submissions outside the open interval by the midpoint, discounts
the weights for the completed night,
and publishes the weighted mean. This works with arbitrary expert
outputs. All operations used for rational experts are executable.

The guarantee holds simultaneously against every expert protected
from day zero on the realized path. The eligible set may change from
one path to another.
-/

namespace Rati.LogicalInduction.Branching.Pool

open Universal Universal.Interval Odds Finset

variable {R ι : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {P : Market Unit R} {n : ℕ}
  {E : ι → Rule (Unit → R)} {π s : ι → R} {j : ι} {G : R}

def repair (x : Path) (P : Market Unit R) : Market Unit R := (tree R x).repair P

def rates (x : Path) (P : Market Unit R) (i : ℕ) :=
  retained x i (P i ()) (P (i + 1) ())

theorem inside (x : Path) (P : Market Unit R) (i : ℕ) :
    repair x P i () ∈ (stream R x).atDay i :=
  (tree R x).repair_mem P i

theorem admissible (x : Path) (P : Market Unit R) :
    Admissible (stream R x) payoff (repair x P) :=
  fun i => (respects_iff (radius_pos R i).le).mpr (inside x P i)

theorem best (x : Path) (P : Market Unit R) :
    Rates (stream R x) payoff (repair x P) (rates x (repair x P)) :=
  retained_best (inside x P)

theorem repair_eq (cap : WealthAt (stream R x) payoff P 0 (G - 1)) : repair x P = P :=
  (tree R x).repair_eq (radius_pos R) cap

variable [Fintype ι]

def market (E : ι → Rule (Unit → R)) (π : ι → R) : Rule (Unit → R) := fun x =>
  aggregate (fun j => repair x (E j x)) π (fun j => rates x (repair x (E j x)))

theorem online (h : ∀ j, Online (E j)) (π : ι → R) : Online (market E π) := by
  intro x y n same
  have eq (j) (i) (hi : i ≤ n) : repair x (E j x) i = repair y (E j y) i := by
    let guard (v : Unit → R) (c : R) :=
      if |v () - c| < radius R i then v else payoff c
    change guard (E j x i) (center R x i) = guard (E j y i) (center R y i)
    rw [center_online R x y i (same.mono hi), h j x y i (same.mono hi)]
  have paid (j) : balance (rates x (repair x (E j x))) n =
      balance (rates y (repair y (E j y))) n := by
    apply prod_congr rfl
    intro i hi
    have lt := mem_range.mp hi
    unfold rates retained frac
    rw [eq j i lt.le, eq j (i+1) lt, center_online R x y i (same.mono lt.le)]
  funext u
  unfold market aggregate pool
  simp only [paid, fun j => eq j n le_rfl]

/-- Simultaneous credit for any set of experts justified in hindsight. -/
theorem wealth (prior : ∀ j, 0 ≤ π j)
    (earned : ∀ k, Credit (stream R x) payoff (E k x) (s k)) (pos : 0 < ∑ k, π k * s k) :
    WealthAt (stream R x) payoff (market E π x) 0 ((∑ k, π k) / (∑ k, π k * s k) - 1) := by
  apply aggregate_wealth (fun k => admissible x (E k x)) (fun k => best x (E k x)) prior _ pos
  intro k
  refine ⟨(earned k).1, (earned k).2.1, fun hk => ?_⟩
  have cap := (earned k).2.2 hk
  rwa [repair_eq cap]

/-- Competition with a single expert with no restriction on any other
expert. The learner has no input identifying the successful expert. -/
theorem one (prior : ∀ k, 0 ≤ π k) (norm : ∑ k, π k = 1)
    (pj : 0 < π j) (g : 1 ≤ G) (cap : WealthAt (stream R x) payoff (E j x) 0 (G - 1)) :
    WealthAt (stream R x) payoff (market E π x) 0 (G / π j - 1) := by
  apply aggregate_one (fun k => admissible x (E k x)) (fun k => best x (E k x)) prior norm pj g
  rwa [repair_eq cap]

/-- One causal price learner, with an in-hindsight guarantee on every
stream covered by any positively weighted expert. -/
theorem safe [Archimedean R] (prior : ∀ k, 0 ≤ π k) (norm : ∑ k, π k = 1)
    (pj : 0 < π j) (g : 1 ≤ G) (cap : WealthAt (stream R x) payoff (E j x) 0 (G - 1)) :
    IsLogicalInductorStream (stream R x) payoff Set.univ (market E π x) :=
  (one prior norm pj g cap).protects (fun n => finiteUpside_of_initial (tree R x).bounded n)

/-- Even if an expert starts with bad submissions, eventual safety
of that expert gives the pool a finite bound from the first date. -/
theorem covers [Archimedean R] (prior : ∀ k, 0 ≤ π k) (norm : ∑ k, π k = 1)
    (pj : 0 < π j) (good : IsLogicalInductorStream (stream R x) payoff Set.univ (E j x)) :
    ∃ B, 1 ≤ B ∧ WealthAt (stream R x) payoff (market E π x) 0 (B - 1) := by
  obtain ⟨D, one, cap⟩ := (tree R x).repair_wealth (radius_pos R) good
  have le : π j ≤ 1 := norm ▸ single_le_sum (f := π) (fun k _ => prior k) (mem_univ j)
  refine ⟨D / π j, by rw [le_div_iff₀ pj, one_mul]; exact le.trans one, ?_⟩
  exact aggregate_one (fun k => admissible x (E k x)) (fun k => best x (E k x)) prior norm pj
    one cap

end Rati.LogicalInduction.Branching.Pool
