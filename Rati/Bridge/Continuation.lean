/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.Bridge.Stopping
import Rati.LogicalInduction.SearchDeadline

/-!
# Ordering two continuations after a shared prefix

On a prefix miss, each branch has a fixed outcome and work requirement.
A serial run pays the prefix once. Failure of the first branch incurs a
directional switch charge and then the work of the second branch. This
additive model requires that trying a branch second preserves its outcome
and cost. A measured single command with backtracking can behave differently.

At a deadline the comparator gets the better receipt from two separate
runs. This is an information benchmark, not a way to run both for free.
-/

namespace Rati.Bridge.Continuation

open Rati.Bridge.LemmaReuse Rati.Bridge.Stopping Rati.LogicalInduction.SearchDeadline

structure Fork where
  spent : ℕ
  branch : Bool → Attempt
  /-- Charged after the indicated branch fails, before trying the other. -/
  switch : Bool → ℕ

def receipt (a : Attempt) : Option ℕ := if a.accepted then some a.work else none

theorem arrives_iff (a : Attempt) (d : ℕ) :
    Receipt.arrives (receipt a) d ↔ a.accepted ∧ a.work ≤ d := by
  cases h : a.accepted <;> simp [Receipt.arrives, receipt, h]

namespace Fork

variable (f : Fork) (b : Bool)

def alone : Attempt := { f.branch b with work := f.spent + (f.branch b).work }

def serial : Attempt :=
  if (f.branch b).accepted then f.alone b
  else ⟨(f.branch (!b)).accepted,
    f.spent + (f.branch b).work + f.switch b + (f.branch (!b)).work⟩

/-- Either order covers the union when allowed to finish. -/
theorem coverage :
    (f.serial b).accepted ↔ (f.branch true).accepted ∨ (f.branch false).accepted := by
  cases b <;> cases ht : (f.branch true).accepted <;> cases hf : (f.branch false).accepted <;>
    simp [serial, alone, ht, hf]

def separate := Receipt.either (receipt (f.alone true)) (receipt (f.alone false))

private theorem separate_iff (d : ℕ) :
    Receipt.arrives f.separate d ↔
      ((f.branch b).accepted ∧ f.spent + (f.branch b).work ≤ d) ∨
      ((f.branch (!b)).accepted ∧ f.spent + (f.branch (!b)).work ≤ d) := by
  cases b <;> simp only [separate, Receipt.either_iff, arrives_iff, alone, Bool.not_false,
    Bool.not_true, or_comm]

/-- If both succeed, only the excess over the faster branch matters.
When only the second succeeds, all failed work and switching time matter. -/
def delay : ℕ :=
  if (f.branch (!b)).accepted then
    if (f.branch b).accepted then (f.branch b).work - (f.branch (!b)).work
    else (f.branch b).work + f.switch b
  else 0

/-- Exact interval of deadlines at which the serial ordering misses an
available proof, even after allowing the serial run extra time. -/
theorem miss_iff (d extra : ℕ) :
    (Receipt.arrives f.separate d ∧ ¬ Receipt.arrives (receipt (f.serial b)) (d + extra)) ↔
      f.spent + (f.branch (!b)).work ≤ d ∧
      d + extra < f.spent + (f.branch (!b)).work + f.delay b := by
  rw [f.separate_iff b, arrives_iff]
  cases ha : (f.branch b).accepted <;> cases hb : (f.branch (!b)).accepted <;>
    simp [serial, alone, delay, ha, hb] <;> omega

def Within (extra : ℕ) : Prop :=
  ∀ d, Receipt.arrives f.separate d → Receipt.arrives (receipt (f.serial b)) (d + extra)

theorem within_iff (extra : ℕ) : f.Within b extra ↔ f.delay b ≤ extra := by
  constructor
  · intro ok
    by_contra! late
    obtain ⟨early, miss⟩ := (f.miss_iff b _ extra).mpr ⟨le_rfl, Nat.add_lt_add_left late _⟩
    exact miss (ok _ early)
  · intro bound d early
    by_contra miss
    obtain ⟨a, b⟩ := (f.miss_iff _ _ _).mp ⟨early, miss⟩
    omega

/-- Preserve every deadline of both standalone attempts. When only the
fallback succeeds, it must be reached at zero additional cost. -/
theorem every_deadline_iff :
    f.Within b 0 ↔ ((f.branch (!b)).accepted →
      if (f.branch b).accepted then (f.branch b).work ≤ (f.branch (!b)).work
      else (f.branch b).work = 0 ∧ f.switch b = 0) := by
  rw [within_iff]
  cases ha : (f.branch b).accepted <;> cases hb : (f.branch (!b)).accepted <;>
    simp [delay, ha, hb, Nat.sub_eq_zero_iff_le]

/-- Treat the two orders as alternatives in the finite stopping problem. -/
def search : Search := ⟨f.serial true, f.serial false⟩

end Fork

variable {G M : Type} (task : G → Fork) (record : G → M)

/-- The record supports a single order per label with uniform slack
exactly when no two goals sharing a label force opposite orders. -/
theorem schedule_iff (extra : ℕ) :
    (∃ order : M → Bool, ∀ g, (task g).Within (order (record g)) extra) ↔
      ∀ g h, record g = record h →
        (task g).delay false ≤ extra ∨ (task h).delay true ≤ extra := by
  simp_rw [Fork.within_iff]
  constructor
  · rintro ⟨order, ok⟩ g h same
    have a := ok g
    have b := ok h
    rw [same] at a
    cases choice : order (record h)
    · exact Or.inl (choice ▸ a)
    · exact Or.inr (choice ▸ b)
  · intro sep
    classical
    let order (m : M) := decide (∃ g, record g = m ∧ extra < (task g).delay false)
    refine ⟨order, fun h => ?_⟩
    by_cases choose : order (record h)
    · rw [choose]
      obtain ⟨g, same, late⟩ := of_decide_eq_true choose
      exact (sep g h same).resolve_left late.not_ge
    · rw [Bool.eq_false_iff.mpr choose]
      exact le_of_not_gt fun late => choose (decide_eq_true ⟨h, rfl, late⟩)

theorem retains (order : M → Bool) :
    Retains (play (Fork.search ∘ task) record order) := by
  intro g win
  simp only [play, Function.comp_apply, Fork.search, Search.play] at win ⊢
  split
  · exact win
  · exact ((task g).coverage false).mpr (((task g).coverage true).mp win)

variable [Fintype G]

def work (order : M → Bool) := ∑ g, ((task g).serial (order (record g))).work

theorem savings (order : M → Bool) :
    saved (Fork.search ∘ task) record order =
      (work task record (fun _ => true) : ℚ) - work task record order := by
  simp only [saved, work, Nat.cast_sum, ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro g _
  cases order (record g) <;> simp [Search.delta, Fork.search]

/-- Hindsight minimum work without a deadline. The theorem optimizes over
decisions made from the given record, with no charge for observing it. -/
theorem best_work [DecidableEq M] (order : M → Bool) :
    work task record (best (Fork.search ∘ task) record) ≤ work task record order := by
  have h := optimal _ _ (retains task record order)
  rw [savings, savings, sub_le_sub_iff_left] at h
  exact_mod_cast h

end Rati.Bridge.Continuation
