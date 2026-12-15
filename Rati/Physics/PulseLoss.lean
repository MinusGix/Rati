/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rati Contributors
-/
module

public import Rati.Physics.Stream
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Field.Rat

/-!
# Which errors should a one-bit reader make?

Three separate reports of one bit, no erasures, at most one error.
All eight inputs are possible. The correct decision is the majority.
We characterize every inclusion-minimal failure set of a clocked reader.
-/

@[expose] public section

namespace Rati.Physics.Stream.Triple

abbrev Word := Bool × Bool × Bool

def log (x : Word) : Log := [some x.1, some x.2.1, some x.2.2]

def truth (x : Word) := if x.1 = x.2.1 then x.1 else x.2.2

theorem valid_iff (x : Word) (b : Bool) : Valid 0 1 b (log x) ↔ truth x = b := by
  rcases x with ⟨(_ | _), (_ | _), (_ | _)⟩ <;> cases b <;> simp [Valid, log, truth]

/-- The two unanimous words, the two last-report faults, and the four
words where the first two reports disagree. -/
def clean (b : Bool) : Word := (b, b, b)
def late (b : Bool) : Word := (b, b, !b)
def splitPair (a c : Bool) : Word := (a, !a, c)

def answer (r : Reader Bool) (x : Word) := r.finish (r.state (log x))

def failures (r : Reader Bool) : Finset Word :=
  Finset.univ.filter fun x => answer r x ≠ truth x

@[simp] theorem mem_failures {r : Reader Bool} {x : Word} :
    x ∈ failures r ↔ answer r x ≠ truth x := by simp [failures]

def error (r : Reader Bool) (x : Word) : ℚ := if x ∈ failures r then 1 else 0

theorem error_nonneg (r : Reader Bool) (x : Word) : 0 ≤ error r x := by
  unfold error
  split <;> simp

/-- The parameters name the mistakes. For commit, they specify which
final report to sacrifice after 01 and 10 respectively. -/
inductive Rule where
  | concede (b : Bool)
  | invert
  | commit (c d : Bool)
  deriving DecidableEq, Repr

namespace Rule

def misses : Rule → Finset Word
  | .concede b => {late b}
  | .invert => {clean false, clean true}
  | .commit c d => {splitPair false c, splitPair true d}

def save : Rule → Bool → Bool → Bool
  | .concede b, a, a' => a == !b && a' == !b
  | .invert, a, a' => a == a'
  | .commit c d, a, a' => if a = a' then a else if a then !d else !c

def finish : Rule → Bool → Bool → Bool
  | .concede b, s, last => if s then !b else last
  | .invert, s, last => if s then !last else last
  | .commit _ _, s, _ => s

/-- The first tick saves the first report. The second forms the summary.
The last tick turns the summary into a decision. -/
def reader (plan : Rule) : Reader Bool where
  start := false
  step
    | 0, _, a => a.getD false
    | 1, a, b => plan.save a (b.getD false)
    | _, s, c => plan.finish s (c.getD false)
  finish := id

theorem realized (plan : Rule) : failures plan.reader = plan.misses := by
  cases plan with
  | concede b => cases b <;> decide
  | invert => decide
  | commit c d => cases c <;> cases d <;> decide

theorem error_eq (plan : Rule) (x : Word) :
    error plan.reader x = if x ∈ plan.misses then 1 else 0 := by rw [error, realized]

end Rule

private def saved (r : Reader Bool) (a b : Bool) := r.state [some a, some b]

private theorem same_answer {r : Reader Bool} {a b c d : Bool}
    (h : saved r a b = saved r c d) (last : Bool) :
    answer r (a, b, last) = answer r (c, d, last) :=
  congrArg r.finish (r.same_future (x := [some a, some b]) (y := [some c, some d])
    rfl h [some last])

/-- A reader correct on both last-report faults and both continuations
of a disagreement must reverse the last report on every agreement. -/
private theorem forced_inversion (r : Reader Bool)
    (ends : ∀ b, late b ∉ failures r) (a : Bool)
    (follow : ∀ c, splitPair a c ∉ failures r) :
    ∀ b, clean b ∈ failures r := by
  have last (b) : answer r (b, b, !b) = b := by
    simpa [late, truth] using ends b
  have diff (b) : saved r b b ≠ saved r a (!a) := by
    intro eq
    have h : answer r (a, !a, !b) = !b := by
      apply Bool.eq_not_of_ne
      simpa [splitPair, truth] using follow (!b)
    have bad := same_answer eq (!b)
    rw [last, h] at bad
    cases b <;> contradiction
  intro b
  have eq : saved r b b = saved r (!b) (!b) :=
    (Bool.eq_not_of_ne (diff b)).trans (Bool.eq_not_of_ne (diff (!b))).symm
  have h := same_answer eq b
  have rev := last (!b)
  rw [Bool.not_not] at rev
  rw [rev] at h
  simp [clean, truth, h]

/-- Every deterministic reader's mistakes contain one of seven sets. -/
theorem frontier (r : Reader Bool) : ∃ plan : Rule, plan.misses ⊆ failures r := by
  by_cases hit : ∃ b, late b ∈ failures r
  · obtain ⟨b, hb⟩ := hit
    exact ⟨.concede b, Finset.singleton_subset_iff.mpr hb⟩
  push Not at hit
  by_cases mixed : ∀ a, ∃ c, splitPair a c ∈ failures r
  · obtain ⟨c, hc⟩ := mixed false
    obtain ⟨d, hd⟩ := mixed true
    exact ⟨.commit c d, Finset.insert_subset hc (Finset.singleton_subset_iff.mpr hd)⟩
  push Not at mixed
  obtain ⟨a, ha⟩ := mixed
  have h := forced_inversion r hit a ha
  exact ⟨.invert, Finset.insert_subset (h false) (Finset.singleton_subset_iff.mpr (h true))⟩

/-- Weights can combine world probabilities with decision-specific losses. -/
def loss (w : Word → ℚ) (r : Reader Bool) : ℚ := ∑ x ∈ failures r, w x

def best (w : Word → ℚ) : ℚ :=
  min (min (w (late false)) (w (late true)))
    (min (w (clean false) + w (clean true))
      (min (w (splitPair false false)) (w (splitPair false true)) +
        min (w (splitPair true false)) (w (splitPair true true))))

theorem loss_lower (w : Word → ℚ) (pos : ∀ x, 0 ≤ w x) (r : Reader Bool) :
    best w ≤ loss w r := by
  obtain ⟨plan, sub⟩ := frontier r
  apply le_trans _ (Finset.sum_le_sum_of_subset_of_nonneg sub (fun x _ _ => pos x))
  unfold best
  cases plan with
  | concede b =>
    rw [Rule.misses, Finset.sum_singleton]
    apply (min_le_left _ _).trans
    cases b <;> simp
  | invert =>
    rw [Rule.misses, Finset.sum_pair (by decide)]
    exact (min_le_right _ _).trans (min_le_left _ _)
  | commit c d =>
    rw [Rule.misses, Finset.sum_pair (by simp [splitPair])]
    apply (min_le_right _ _).trans
    apply (min_le_right _ _).trans
    apply add_le_add
    · cases c <;> simp
    · cases d <;> simp

private theorem choose_min (v : Bool → ℚ) : ∃ b, v b = min (v false) (v true) := by
  by_cases h : v false ≤ v true
  · exact ⟨false, (min_eq_left h).symm⟩
  · exact ⟨true, (min_eq_right (le_of_not_ge h)).symm⟩

private theorem attain_min {v : Rule → ℚ} {x y : ℚ} (a b : Rule)
    (ha : v a = x) (hb : v b = y) : ∃ plan, v plan = min x y := by
  rcases le_total x y with h | h
  · exact ⟨a, ha.trans (min_eq_left h).symm⟩
  · exact ⟨b, hb.trans (min_eq_right h).symm⟩

theorem best_attained (w : Word → ℚ) : ∃ plan : Rule, loss w plan.reader = best w := by
  obtain ⟨b, hb⟩ := choose_min (fun i => w (late i))
  obtain ⟨c, hc⟩ := choose_min (fun i => w (splitPair false i))
  obtain ⟨d, hd⟩ := choose_min (fun i => w (splitPair true i))
  unfold best
  obtain ⟨p, hp⟩ := attain_min (v := fun plan => loss w plan.reader)
    (x := w (clean false) + w (clean true))
    (y := w (splitPair false c) + w (splitPair true d)) .invert (.commit c d)
    (by rw [loss, Rule.realized, Rule.misses, Finset.sum_pair (by decide)])
    (by rw [loss, Rule.realized, Rule.misses, Finset.sum_pair (by simp [splitPair])])
  rw [← hb, ← hc, ← hd]
  exact attain_min (v := fun plan => loss w plan.reader) (.concede b) p
    (by rw [loss, Rule.realized, Rule.misses, Finset.sum_singleton]) hp

end Rati.Physics.Stream.Triple
