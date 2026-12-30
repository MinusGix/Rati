/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextObservationTables

/-!
# Finite criterion for the exact observation threshold

A counterexample requires only two finite Boolean matrices. Each must
satisfy specified rational linear constraints. The failing matrix needs
strictly more than 2^d rows, where d ≥ 1 is the observation order. The
other matrix needs at least 2^d. At most one pair of columns per failing
row is needed. No search over record types or infinite families remains.
-/

namespace Rati.Bridge.RestrictedContext.Observation

open Finset
open Rati.Math.Stiemke

variable {n m k h d : ℕ}

namespace Table

variable (A : Table n k)

/-- The obstruction on the failing matrix is also a linear system.
Coefficients are unrestricted in sign. -/
def Blocked : Prop := ∃ c, Obstruction univ (gap A) univ c

theorem blocked_iff : Blocked A ↔ ¬ Works A := by
  constructor
  · rintro ⟨c, bad⟩ ⟨μ, pos, eq⟩
    exact incompatible_on univ (gap A) pos (fun i _ => eq i) bad
  rw [Works, not_exists_iff]
  rintro ⟨s, _, c, bad⟩
  refine ⟨fun j => if j ∈ s then c j else 0, ?_⟩
  simpa only [Obstruction, ite_mul, zero_mul, sum_ite_mem, univ_inter] using bad

private def sample (u : Fin n → ℚ) (pos : ∀ i, 0 < u i) : Sample (Fin n) (Bool × Fin k) :=
  ⟨univ, A, u, fun i _ => pos i⟩

private theorem single_state (u : Fin n → ℚ) (pos : ∀ i, 0 < u i) :
    Feasible (sample A u pos) (fun _ => ()) ↔ Works A := by
  have eq (μ : Fin n → ℚ) (j : Fin k) :
      (∑ i, μ i * gap A j i) = 0 ↔
      total (sample A u pos) μ (true, j) = total (sample A u pos) μ (false, j) := by
    simp only [gap, mul_sub, sum_sub_distrib, sub_eq_zero, total, sample]
  constructor
  · rintro ⟨μ, positive, read⟩
    exact ⟨μ, positive, fun j => (eq μ j).mpr (read j rfl)⟩
  rintro ⟨μ, positive, sums⟩
  refine ⟨μ, positive, fun j x y _ => ?_⟩
  have e := (eq μ j).mp (sums j)
  cases x <;> cases y <;> first | rfl | exact e | exact e.symm

/-- A pair passing all three linear tests directly witnesses failure of
identifiability, using two inputs and a constant record. -/
theorem refute (B : Table m k) (left : n ≤ h) (right : m ≤ h)
    (law : Compatible A B d) (yes : Works A) (no : Blocked B) :
    ¬ Determines h d := by
  intro good
  obtain ⟨u, v, hu, hv, one, one', moments⟩ := law
  have agree : Agree (sample A u hu) (sample B v hv) d := by
    intro l hl
    let p : Panel k d := ⟨⟨l.length, Nat.lt_succ_of_le hl⟩, l.get⟩
    have e := moments p
    have full : List.ofFn p.2 = l := List.ofFn_get _
    change mass (sample A u hu) (List.ofFn p.2) = mass (sample B v hv) (List.ofFn p.2) at e
    exact full ▸ e
  have verdict := good _ _ (fun _ => ()) (by simpa [sample] using left)
    (by simpa [sample] using right) one one' agree
  rw [single_state, single_state] at verdict
  exact (blocked_iff _).mp no (verdict.mp yes)

end Table

/-- A finite disjunction, each disjunct consisting only of rational linear
constraints. The teacher weights are separate from the pricing weights. -/
def Counterexample (h d : ℕ) : Prop :=
  ∃ n m k, 2 ^ d ≤ n ∧ n ≤ h ∧ 2 ^ d < m ∧ m ≤ h ∧ k ≤ m ∧
    ∃ (A : Table n k) (B : Table m k), Table.Compatible A B d ∧ Table.Works A ∧ Table.Blocked B

private theorem extract {H K X Z M : Type} {s : Sample H (X × Z)}
    {t : Sample K (X × Z)} {store : X → M}
    (a : s.support.card ≤ h) (b : t.support.card ≤ h)
    (hs : (∑ w ∈ s.support, s.weight w) = 1) (ht : (∑ w ∈ t.support, t.weight w) = 1)
    (law : Agree s t (d + 1)) (yes : Feasible s store) (no : ¬ Feasible t store) :
    Counterexample h (d + 1) := by
  have diff : ¬ Same s t := fun same => no (same.transfer yes)
  have many : 2 ^ (d + 1) < t.support.card :=
    lt_of_not_ge fun le => no (transfer law le yes)
  rw [comparison_iff] at no
  push Not at no
  obtain ⟨tests, small, fails⟩ := no
  exact ⟨_, _, _, (size_of_difference law diff).1, a, many, b, small, _, _,
    compatible_project (columns store tests) hs ht law, yes.restrict tests,
    (Table.blocked_iff _).mpr fails⟩

/-- The observation question for all records on all claim spaces reduces
exactly to the bounded comparison matrices above. -/
theorem finite_iff (pos : 0 < d) : ¬ Determines h d ↔ Counterexample h d := by
  constructor
  · cases d with
    | zero => omega
    | succ d =>
      intro no
      by_contra none
      apply no
      intro H K X Z M s t store a b hs ht law
      exact ⟨fun yes => by_contra fun bad => none (extract a b hs ht law yes bad),
        fun yes => by_contra fun bad => none (extract b a ht hs law.symm yes bad)⟩
  rintro ⟨_, _, _, _, left, _, right, _, A, B, law, yes, no⟩
  exact Table.refute A B left right law yes no

end Rati.Bridge.RestrictedContext.Observation
