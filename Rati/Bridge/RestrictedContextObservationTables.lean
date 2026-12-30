/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.RestrictedContextObservationUpper

/-!
# Restricting observations to a bounded comparison table

A selected finite set of comparisons becomes a Boolean matrix. Rows are
plausible worlds. Each pair of columns compares the two sides of a single
spread. Failure of a proposed record is already visible in a table with
at most as many pairs as rows. Selecting these columns preserves every
available joint law, at the same observation order.
-/

namespace Rati.Bridge.RestrictedContext.Observation

open Finset
open Rati.Math.Stiemke Rati.LogicalInduction

variable {n k d : ℕ} {H K Q X Z M : Type}

abbrev Table (n k : ℕ) := Fin n → Bool × Fin k → Bool

/-- A bounded list of questions with their prescribed answers. -/
abbrev Panel (k d : ℕ) := Σ j : Fin (d + 1), Fin j.val → (Bool × Fin k) × Bool

namespace Table

variable (A : Table n k)

def gap (j : Fin k) (i : Fin n) : ℚ := bit (A i (true, j)) - bit (A i (false, j))

def Works : Prop := ∃ μ, Balances univ (gap A) μ

noncomputable def frequency (μ : Fin n → ℚ) (p : Panel k d) : ℚ := by
  classical
  exact ∑ i with Matches (A i) (List.ofFn p.2), μ i

/-- Observational compatibility of two matrices is a finite rational
linear system in two independent survey distributions. -/
def Compatible {m : ℕ} (B : Table m k) (d : ℕ) : Prop :=
  ∃ u v, (∀ i, 0 < u i) ∧ (∀ i, 0 < v i) ∧ (∑ i, u i) = 1 ∧ (∑ i, v i) = 1 ∧
    ∀ p : Panel k d, frequency A u p = frequency B v p

end Table

variable (s : Sample H Q) (ask : Bool × Fin k → Q)

/-- Relabel the supported rows and read only the selected columns. -/
noncomputable def project : Table s.support.card k :=
  fun i q => s.table (s.support.equivFin.symm i) (ask q)

private theorem enumerate (g : H → ℚ) :
    (∑ i, g (s.support.equivFin.symm i)) = ∑ w ∈ s.support, g w := by
  rw [sum_subtype s.support (F := inferInstanceAs (Fintype ↥s.support)) (fun _ => Iff.rfl)]
  exact s.support.equivFin.symm.sum_comp (fun w => g w)

private theorem mass_project (p : Panel k d) :
    Table.frequency (project s ask) (fun i => s.weight (s.support.equivFin.symm i)) p =
      mass s ((List.ofFn p.2).map fun z => (ask z.1, z.2)) := by
  classical
  unfold Table.frequency mass
  rw [sum_filter, sum_filter, ← enumerate]
  refine Fintype.sum_congr _ _ fun i => ?_
  have eq : Matches (project s ask i) (List.ofFn p.2) ↔
      Matches (s.table (s.support.equivFin.symm i))
        ((List.ofFn p.2).map fun z => (ask z.1, z.2)) := by
    simp [Matches, project]
  simp only [eq]

theorem compatible_project {s : Sample H Q} {t : Sample K Q}
    (hs : (∑ w ∈ s.support, s.weight w) = 1) (ht : (∑ w ∈ t.support, t.weight w) = 1)
    (law : Agree s t d) :
    Table.Compatible (project s ask) (project t ask) d := by
  refine ⟨fun i => s.weight (s.support.equivFin.symm i),
    fun i => t.weight (t.support.equivFin.symm i), fun i => s.pos _ (Subtype.property _),
    fun i => t.pos _ (Subtype.property _), (enumerate s _).trans hs,
    (enumerate t _).trans ht, fun p => ?_⟩
  rw [mass_project, mass_project]
  apply law
  rw [List.length_map, List.length_ofFn]
  exact Nat.le_of_lt_succ p.1.isLt

private theorem projected_sum (μ : H → ℚ) (j : Fin k) :
    (∑ i, μ (s.support.equivFin.symm i) * Table.gap (project s ask) j i) =
      total s μ (ask (true, j)) - total s μ (ask (false, j)) := by
  rw [total, total, ← sum_sub_distrib, ← enumerate]
  simp only [Table.gap, project, mul_sub]

theorem works_project :
    Table.Works (project s ask) ↔ ∃ μ, (∀ w ∈ s.support, 0 < μ w) ∧
      ∀ j, total s μ (ask (true, j)) = total s μ (ask (false, j)) := by
  classical
  constructor
  · rintro ⟨u, pos, eq⟩
    let μ := fun w => if h : w ∈ s.support then u (s.support.equivFin ⟨w, h⟩) else 0
    refine ⟨μ, fun w hw => ?_, fun j => sub_eq_zero.mp ?_⟩
    · simp only [μ, dite_eq_left hw]
      exact pos _ (mem_univ _)
    rw [← projected_sum]
    have e (i) : μ (s.support.equivFin.symm i) = u i := by
      simp only [μ, dite_eq_left (Subtype.property _), Subtype.coe_eta, Equiv.apply_symm_apply]
    simp only [e, eq]
  rintro ⟨μ, pos, eq⟩
  exact ⟨fun i => μ (s.support.equivFin.symm i), fun i _ => pos _ (Subtype.property _),
    fun j => (projected_sum s ask μ j).trans (sub_eq_zero.mpr (eq j))⟩

variable (a : Sample H (X × Z)) (store : X → M)

noncomputable def columns (tests : Finset (Test store Z)) :
    Bool × Fin tests.card → X × Z := fun q =>
  let e := (tests.equivFin.symm q.2).val
  (if q.1 then e.left else e.right, e.query)

/-- Restrict a feasible record to any number of comparisons. -/
theorem Feasible.restrict {a : Sample H (X × Z)} {store : X → M} (good : Feasible a store)
    (tests : Finset (Test store Z)) : Table.Works (project a (columns store tests)) := by
  obtain ⟨μ, pos, read⟩ := good
  apply (works_project _ _).mpr
  refine ⟨μ, pos, fun j => ?_⟩
  let e := (tests.equivFin.symm j).val
  exact read e.query e.same

/-- Checking up to the row count suffices, even for infinite claim types. -/
theorem comparison_iff :
    Feasible a store ↔ ∀ tests : Finset (Test store Z), tests.card ≤ a.support.card →
      Table.Works (project a (columns store tests)) := by
  constructor
  · exact fun good tests _ => good.restrict tests
  intro checks
  obtain ⟨tests, few, enough⟩ := finite_test a.support (gap (payoff a) (spread store))
  obtain ⟨μ, pos, cmp⟩ := (works_project _ _).mp (checks tests few)
  have full : ∀ e : Test store Z, total a μ (e.left, e.query) = total a μ (e.right, e.query) := by
    have eq := enough μ
    simp only [spread_gap, payoff, mul_sub, sum_sub_distrib, sub_eq_zero] at eq
    apply eq
    intro e he
    have yes := cmp (tests.equivFin ⟨e, he⟩)
    simpa only [columns, Equiv.symm_apply_apply, Bool.false_eq_true, ↓reduceIte, total] using yes
  exact ⟨μ, pos, fun z x y h => full ⟨x, y, h, z⟩⟩

end Rati.Bridge.RestrictedContext.Observation
