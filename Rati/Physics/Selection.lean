/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.Experiment
public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.Basic
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum

/-!
# Intervention against selection

Each type has a fixed number of descendants per generation under a given protocol.
We ask which ways of grouping types preserve the dynamics, then price a change
in the growth conditions from the outside. No member of the population chooses.
-/

@[expose] public section

namespace Rati.Physics.Selection

variable {I X Y : Type}

/-- Synchronous reproduction with hereditary types and no mutation. -/
def breed (rate population : X → ℕ) (x : X) : ℕ := population x * rate x

/-- The intervention sets conditions for the entire run. -/
def culture (rate : I → X → ℕ) : Experiment I (X → ℕ) (ℕ → X → ℕ) :=
  ⟨fun i p => history (breed (rate i)) p⟩

theorem population_at (rate : I → X → ℕ) (i : I) (p : X → ℕ) (t : ℕ) (x : X) :
    (culture rate).run i p t x = p x * rate i x ^ t := by
  change history (breed (rate i)) p t x = _
  induction t with
  | zero => simp
  | succ t ih => rw [history_succ, breed, ih, pow_succ, mul_assoc]

section Grouping

variable [Fintype X] [DecidableEq Y] (group : X → Y)

/-- Count members by a chosen classification. -/
def aggregate (p : X → ℕ) (y : Y) : ℕ :=
  ∑ x, if group x = y then p x else 0

/-- Exact criterion for a coarser description to reproduce every population history.
Necessity uses only one generation and single-founder populations. -/
theorem aggregate_iff (rate : I → X → ℕ) (coarse : I → Y → ℕ) :
    (∀ i p, aggregate group ∘ (culture rate).run i p =
      (culture coarse).run i (aggregate group p)) ↔
    ∀ i x, rate i x = coarse i (group x) := by
  constructor
  · intro h i x
    classical
    let founder : X → ℕ := fun z => if z = x then 1 else 0
    have hx := congrFun (congrFun (h i founder) 1) (group x)
    simp only [Function.comp_apply, aggregate, population_at, pow_one, founder] at hx
    rw [Finset.sum_eq_single x, Finset.sum_eq_single x] at hx
    · simpa using hx
    all_goals intros; simp_all
  · intro h i p
    funext t y
    simp only [Function.comp_apply, aggregate, population_at, Finset.sum_mul]
    apply Finset.sum_congr rfl
    intro x _
    by_cases he : group x = y <;> simp [he, h]

/-- A single pair of types with different responses rules out every fixed
coarse growth law that groups them together. -/
theorem no_aggregate_of_conflict (rate : I → X → ℕ) {i : I} {x x' : X}
    (same : group x = group x') (different : rate i x ≠ rate i x') :
    ¬ ∃ coarse : I → Y → ℕ, ∀ j p, aggregate group ∘ (culture rate).run j p =
      (culture coarse).run j (aggregate group p) := by
  rintro ⟨coarse, h⟩
  have hr := (aggregate_iff group rate coarse).mp h
  exact different (by rw [hr, hr, same])

end Grouping

/-! ## A subsidy that changes which type proliferates -/

/-- Only responsive types reproduce faster when subsidized. -/
def growth (subsidy responsive : Bool) : ℕ :=
  if subsidy && responsive then 2 else 1

/-- One unit of external benefit per responsive descendant at the horizon.
A subsidy costs a fixed amount once, independent of population. -/
def net (p : Bool → ℕ) (t : ℕ) (cost : ℚ) (subsidy : Bool) : ℚ :=
  ((culture growth).run subsidy p t true : ℚ) - if subsidy then cost else 0

theorem subsidy_iff (p : Bool → ℕ) (t : ℕ) (cost : ℚ) :
    net p t cost false < net p t cost true ↔ cost < (p true : ℚ) * (2^t - 1) := by
  simp only [net, population_at, growth, Bool.and_true, Bool.false_eq_true,
    ↓reduceIte, one_pow, mul_one, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sub_zero]
  constructor <;> intro h <;> linarith

/-- Total headcount evolves autonomously in the passive setting. -/
theorem passive_total (p : Bool → ℕ) :
    aggregate (fun _ : Bool => ()) ∘ (culture growth).run false p =
      history (breed (fun _ : Unit => 1)) (aggregate (fun _ : Bool => ()) p) :=
  (aggregate_iff (fun _ : Bool => ()) (fun _ : Unit => growth false)
    (fun _ _ => 1)).mpr (by intro _ x; cases x <;> rfl) () p

/-- Once subsidies are possible, that description no longer works. -/
theorem total_fails :
    ¬ ∃ coarse : Bool → Unit → ℕ, ∀ i p,
      aggregate (fun _ : Bool => ()) ∘ (culture growth).run i p =
        (culture coarse).run i (aggregate (fun _ : Bool => ()) p) :=
  no_aggregate_of_conflict _ growth (i := true) (x := true) (x' := false) rfl (by decide)

end Rati.Physics.Selection
