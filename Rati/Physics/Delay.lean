/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Rati.Physics.Experiment
public import Mathlib.Data.Nat.Basic

/-!
# Finite access to an unbounded arrival time

A pulse is guaranteed to arrive at some natural time. A query specifies a deadline
and reads whether the pulse has already arrived. The full response identifies the
arrival time. A single finite adaptive tree can recover strictly less.
-/

@[expose] public section

namespace Rati.Physics.Delay

open Experiment

def pulse : Experiment ℕ ℕ Bool := ⟨fun deadline arrival => decide (arrival ≤ deadline)⟩

theorem distinguishable : Function.Injective pulse.response := by
  intro a b h
  have ha := congrFun h a
  have hb := congrFun h b
  simp only [Experiment.response, pulse, le_refl, decide_true, Bool.true_eq,
    decide_eq_true_eq] at ha hb
  exact le_antisymm hb ha

/-- For the family of point masses at all possible arrival times, eventual arrival
is certain under every distribution, but no finite deadline is uniformly certain. -/
theorem no_uniform_deadline :
    (∀ a, ∃ t, pulse.run t a = true) ∧ ¬ ∃ t, ∀ a, pulse.run t a = true := by
  constructor
  · exact fun a => ⟨a, by simp [pulse]⟩
  · rintro ⟨t, ht⟩
    exact Nat.not_succ_le_self t (of_decide_eq_true (ht (t + 1)))

variable {A : Type}

/-- Only the all-negative branch matters for sufficiently late arrivals. -/
theorem tail_constant (test : Test ℕ Bool A) :
    ∃ n, ∀ a ≥ n, pulse.conduct a test = pulse.conduct n test := by
  induction test with
  | done => exact ⟨0, fun _ _ => rfl⟩
  | ask t next ih =>
    obtain ⟨n, hn⟩ := ih false
    let m := max n (t + 1)
    refine ⟨m, fun a ha => ?_⟩
    have neg : ∀ j ≥ m, pulse.run t j = false := by
      intro j hj
      exact decide_eq_false (by omega : ¬ j ≤ t)
    rw [conduct, conduct, neg a ha, neg m le_rfl]
    exact (hn a (le_trans (le_max_left _ _) ha)).trans (hn m (le_max_left _ _)).symm

/-- Query decreasing deadlines. The result truncates the arrival time at n. -/
def scan (f : ℕ → A) : ℕ → Test ℕ Bool A
  | 0 => .done (f 0)
  | n + 1 => .ask n fun seen => if seen then scan f n else .done (f (n + 1))

theorem scan_spec (f : ℕ → A) (a n : ℕ) :
    pulse.conduct a (scan f n) = f (min a n) := by
  induction n with
  | zero => simp [scan, conduct]
  | succ n ih =>
    rw [scan, conduct]
    by_cases h : a ≤ n
    · have yes : pulse.run n a = true := decide_eq_true h
      rw [yes, ite_eq_left rfl, ih, min_eq_left h, min_eq_left (by omega)]
    · have no : pulse.run n a = false := decide_eq_false h
      rw [no, ite_eq_right (by decide), conduct, min_eq_right (by omega)]

/-- Exact boundary for finite, resettable experiments on this infinite context space. -/
theorem testable_iff (f : ℕ → A) :
    (∃ test : Test ℕ Bool A, ∀ a, pulse.conduct a test = f a) ↔
      ∃ n, ∀ a ≥ n, f a = f n := by
  constructor
  · rintro ⟨test, ht⟩
    obtain ⟨n, hn⟩ := tail_constant test
    exact ⟨n, fun a ha => by rw [← ht, ← ht, hn a ha]⟩
  · rintro ⟨n, hn⟩
    refine ⟨scan f n, fun a => ?_⟩
    rw [scan_spec]
    rcases le_total a n with h | h
    · rw [min_eq_left h]
    · rw [min_eq_right h, hn a h]

theorem parity_impossible :
    ¬ ∃ test : Test ℕ Bool ℕ, ∀ a, pulse.conduct a test = a % 2 := by
  rw [testable_iff (fun a => a % 2)]
  rintro ⟨n, hn⟩
  have := hn (n + 1) (by omega)
  omega

end Rati.Physics.Delay
