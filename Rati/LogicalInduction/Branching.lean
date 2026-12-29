/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchForecast
import Rati.LogicalInduction.BranchLower

/-!
# When is a safe market learnable from the public evidence?

For the one-claim branching market, every evidence stream separately
admits a uniformly safe market. A *single* price rule seeing the public
prefix works on a family precisely when the family is countable. A
common capital guarantee is stronger. It is equivalent to a common
mistake bound for sequential prediction. All these statements are
pathwise and make no probability or computability assumption.
-/

namespace Rati.LogicalInduction.Branching

open Universal Universal.Interval

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {x y : Path} {m n : ℕ}

variable {S : Set Path}

/-- One rule must work on every path. By `prefix_iff_interval` the rule sees
exactly today's public interval, equivalently the evidence through today. -/
def Learnable (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (S : Set Path) : Prop :=
  ∃ M : Rule (Unit → R), Online M ∧
    ∀ x ∈ S, IsLogicalInductorStream (stream R x) payoff Set.univ (M x)

/-- A uniform requirement on all the prefixes of all the paths. -/
def Uniform (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (S : Set Path) : Prop :=
  ∃ (M : Rule (Unit → R)) (K : R), Online M ∧
    ∀ x ∈ S, WealthAt (stream R x) payoff (M x) 0 K

/-- Existence on each single path has no complexity requirement. -/
theorem offline (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    (x : Path) :
    ∃ P, WealthAt (stream R x) payoff P 0 (8 * 2 ^ 16 - 1) ∧
      IsLogicalInductorStream (stream R x) payoff Set.univ P := by
  let f : Rule Bool := fun _ i => x i
  have online : Online f := fun _ _ _ _ => rfl
  have bound : ∀ n, errors f x n ≤ 0 := fun _ => by simp [errors, f]
  exact ⟨_, wealth_of_errors online bound, safe_of_errors online bound⟩

/-- Every family that an online market can protect against every schedule
is countable. Conversely one such rule exists on each countable family. -/
theorem learnable_iff_countable [Archimedean R] : Learnable R S ↔ Countable S := by
  rw [← prediction_iff_countable]
  constructor
  · rintro ⟨M, online, safe⟩
    exact ⟨readPrice M, read_online online, fun x hx => mistakes_of_safe (safe x hx)⟩
  rintro ⟨f, online, fits⟩
  refine ⟨forecast R f, forecast_online online, fun x hx => ?_⟩
  obtain ⟨_, ok⟩ := fits x hx
  exact safe_of_errors online ok

/-- The number of mistakes can be bounded uniformly iff the capital bound
works uniformly. No deadline for the last mistake is required. -/
theorem uniform_iff [Archimedean R] : Uniform R S ↔
    ∃ (f : Rule Bool) (d : ℕ), Online f ∧ ∀ x ∈ S, ∀ n, errors f x n ≤ d := by
  constructor
  · rintro ⟨M, K, online, bound⟩
    obtain ⟨d, hd⟩ := exists_nat_gt (4*K)
    refine ⟨readPrice M, d, read_online online, fun x hx n => ?_⟩
    have le := mistake_bound (bound x hx) hd.le n
    rw [Nat.zero_add] at le
    exact le
  rintro ⟨f, d, online, h⟩
  exact ⟨forecast R f, _, forecast_online online, fun x hx => wealth_of_errors online (h x hx)⟩

theorem Uniform.learnable (h : Uniform R S) : Learnable R S := by
  obtain ⟨M, K, online, bound⟩ := h
  exact ⟨M, online, fun x hx =>
    (bound x hx).protects (fun i => finiteUpside_of_initial (tree R x).bounded i)⟩

/-- The diagonal path can be specified recursively, independently of the
tester's choice of a mistake bound. -/
theorem no_universal_rule [Archimedean R] : ¬Learnable R Set.univ := by
  rintro ⟨M, online, safe⟩
  obtain ⟨x, miss⟩ := contrary (read_online online)
  obtain ⟨d, cap⟩ := mistakes_of_safe (safe x trivial)
  obtain ⟨n, done⟩ := eventual cap
  exact miss n (done n le_rfl)

end Rati.LogicalInduction.Branching
