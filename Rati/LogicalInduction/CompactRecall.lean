/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactAnnouncementBranchCriterion

/-!
# A market in which one bit of memory matters

Each round begins with one of two prices and ends at the midpoint.
An arbitrary library of expressible bits is equivalent to remembering
the opening price on a specified subset of rounds. No more than one
bit per selected round is needed to reproduce its distinctions.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Recall

open Announcement Announcement.Branch
open Game (Strategy)

variable {P Q R S : Market Unit ℚ} {U : Set ℕ} {z : Strategy Unit}
  {J : Library Unit} {k n t : ℕ} {p : Unit → ℚ} {x : (Unit → ℚ) → ℚ}

def low (_ : Unit) : ℚ := 1/4

def high (_ : Unit) : ℚ := 3/4

def middle (_ : Unit) : ℚ := 1/2

def menus (t : ℕ) : Set (Unit → ℚ) :=
  if t % 2 = 0 then {low, high} else {middle}

def worlds : WorldStream Bool := .const Set.univ

def pay (w : Bool) (_ : Unit) : ℚ := if w then 1 else 0

theorem opened : p ∈ menus (2 * k) ↔ p = low ∨ p = high := by simp [menus]

theorem closed : p ∈ menus (2 * k + 1) ↔ p = middle := by simp [menus, Nat.add_mod]

theorem parity (t : ℕ) : (∃ k, t = 2 * k) ∨ ∃ k, t = 2 * k + 1 := by
  by_cases even : t % 2 = 0
  · exact .inl ⟨t/2, by omega⟩
  exact .inr ⟨t/2, by omega⟩

def visible (J : Library Unit) : Set ℕ :=
  {k | ∃ x, Bit menus J (2 * k) x ∧ x low ≠ x high}

def Remembers (U : Set ℕ) (z : Strategy Unit) :=
  ∀ P Q, Panel.Fits menus P → Panel.Fits menus Q → ∀ t, P t = Q t →
    (∀ k ∈ U, 2 * k < t → P (2 * k) = Q (2 * k)) → z P t = z Q t

theorem identified (ne : x low ≠ x high) (hp : P (2 * k) ∈ menus (2 * k))
    (hq : Q (2 * k) ∈ menus (2 * k)) (same : x (P (2 * k)) = x (Q (2 * k))) :
    P (2 * k) = Q (2 * k) := by
  rcases opened.mp hp with l | l <;> rcases opened.mp hq with r | r <;>
    rw [l, r] at same ⊢ <;> first | exact (ne same).elim | exact (ne same.symm).elim

theorem stored_iff : Stored menus J z ↔ Remembers (visible J) z := by
  classical
  constructor
  · rintro ⟨F, valid, read⟩ P Q hp hq t now before
    apply read P Q hp hq t now
    intro i lt x hx
    rcases parity i with ⟨k, rfl⟩ | ⟨k, rfl⟩
    · by_cases ne : x low ≠ x high
      · rw [before k ⟨_, valid _ _ hx, ne⟩ lt]
      have eq := not_not.mp ne
      rcases opened.mp (hp (2 * k)) with l | l <;> rcases opened.mp (hq (2 * k)) with r | r <;>
        rw [l, r] <;> first | exact eq | exact eq.symm
    rw [closed.mp (hp _), closed.mp (hq _)]
  intro h
  choose! g bit ne using fun k (hk : k ∈ visible J) => hk
  let F t := if t % 2 = 0 ∧ t/2 ∈ visible J then ({g (t/2)} : Finset _) else ∅
  refine ⟨F, ?_, fun P Q hp hq t now read => h P Q hp hq t now fun k hk lt => ?_⟩
  · intro i x hx
    unfold F at hx
    split at hx
    next hit =>
      rw [mem_singleton.mp hx]
      have eq : 2 * (i/2) = i := by omega
      have ok := bit _ hit.2
      rw [eq] at ok
      exact ok
    simp at hx
  exact identified (ne _ hk) (hp _) (hq _) (read _ lt _ (by simp [F, hk]))

def question (p : Unit → ℚ) := 2 * p () - 1/2

def oneBit : Library Unit := fun _ => {question}

theorem all_visible : visible oneBit = Set.univ := by
  ext k
  refine iff_of_true ⟨question, ⟨rfl, ((Scalar.const 2).mul (.price ())).sub (.const _), ?_⟩,
    by norm_num [question, low, high]⟩ trivial
  intro p hp
  rcases opened.mp hp with rfl | rfl <;> norm_num [question, low, high]

end Recall

end Rati.LogicalInduction.Compact
