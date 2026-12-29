/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

public import Mathlib.Data.Nat.Basic

/-!
# Which information survives redundant parentheses?

A length and an opening-parenthesis count are two features of an anonymous
offer. Assume the remaining features do not change when two characters
and one opening parenthesis are added. We study this action on count
vectors, without claiming it captures all changes of notation.

The invariant record retains the length minus twice the count. A finite
axis-aligned tree that reads only the two raw coordinates and the other
features cannot use even this invariant length if its decisions must be
unchanged under arbitrarily many wrappers.
-/

@[expose] public section

namespace Rati.Bridge.OfferInvariance

variable {X A : Type}

/-- The unwrapped component is a count, not the text of a stripped formula. -/
structure Record (X : Type) where
  core : ℕ
  opens : ℕ
  other : X

def length (r : Record X) := r.core + 2 * r.opens

def reduced (n k : ℕ) := n - 2 * k

@[simp] theorem reduced_length (r : Record X) : reduced (length r) r.opens = r.core := by
  simp [reduced, length]

theorem reduced_add (n k d : ℕ) : reduced (n + 2 * d) (k + d) = reduced n k := by
  unfold reduced
  omega

def wrap (r : Record X) (d : ℕ) : Record X := {r with opens := r.opens + d}

def keep (r : Record X) := (r.core, r.other)

/-- Equality of the retained records is equivalent to a common extension. -/
theorem same_iff (r s : Record X) :
    keep r = keep s ↔ ∃ i j, wrap r i = wrap s j := by
  rcases r with ⟨n, k, x⟩
  rcases s with ⟨m, l, y⟩
  simp only [keep, Prod.mk.injEq, wrap, Record.mk.injEq]
  exact ⟨fun h => ⟨l, k, h.1, Nat.add_comm _ _, h.2⟩,
    fun ⟨_, _, h⟩ => ⟨h.1, h.2.2⟩⟩

def Stable (f : Record X → A) := ∀ r, f (wrap r 1) = f r

theorem Stable.many {f : Record X → A} (h : Stable f) (r : Record X) (d : ℕ) :
    f (wrap r d) = f r := by
  induction d with
  | zero => rfl
  | succ d ih => exact (h (wrap r d)).trans ih

/-- Every stable action or numerical forecast is a function of the record. -/
theorem stable_iff (f : Record X → A) :
    Stable f ↔ ∃ g : ℕ × X → A, ∀ r, f r = g (keep r) := by
  constructor
  · intro h
    refine ⟨fun p => f ⟨p.1, 0, p.2⟩, fun r => ?_⟩
    simpa [keep, wrap] using h.many ⟨r.core, 0, r.other⟩ r.opens
  · rintro ⟨g, hg⟩ r
    rw [hg, hg]
    rfl

/-- Raw count comparisons and arbitrary tests confined to other features. -/
inductive Tree (X A : Type)
  | leaf (a : A)
  | sizeCut (n : ℕ) (left right : Tree X A)
  | openCut (k : ℕ) (left right : Tree X A)
  | test (p : X → Bool) (left right : Tree X A)

namespace Tree

def run (r : Record X) : Tree X A → A
  | .leaf a => a
  | .sizeCut n l h => if length r ≤ n then run r l else run r h
  | .openCut k l h => if r.opens ≤ k then run r l else run r h
  | .test p l h => if p r.other then run r l else run r h

def after (x : X) : Tree X A → A
  | .leaf a => a
  | .sizeCut _ _ h | .openCut _ _ h => after x h
  | .test p l h => if p x then after x l else after x h

def bound : Tree X A → ℕ
  | .leaf _ => 0
  | .sizeCut k _ h | .openCut k _ h => max k h.bound
  | .test _ l h => max l.bound h.bound

/-- Sufficiently many wrappers force every raw comparison to its high branch. -/
theorem saturated (t : Tree X A) (r : Record X) (h : t.bound < r.opens) :
    run r t = after r.other t := by
  induction t with
  | leaf => rfl
  | sizeCut k l u _ ih =>
    simp only [bound, max_lt_iff] at h
    have gt : ¬length r ≤ k := by unfold length; omega
    simp [run, after, gt, ih h.2]
  | openCut k l u _ ih =>
    simp only [bound, max_lt_iff] at h
    simp [run, after, Nat.not_le.mpr h.1, ih h.2]
  | test p l u il iu =>
    simp only [bound, max_lt_iff] at h
    simp only [run, after, il h.1, iu h.2]

theorem stable_raw_iff (t : Tree X A) :
    Stable (fun r => run r t) ↔ ∀ r, run r t = after r.other t := by
  constructor
  · intro stable r
    refine (stable.many r (t.bound + 1)).symm.trans (saturated t _ ?_)
    simp only [wrap]
    omega
  · intro h r
    exact (h _).trans (h r).symm

/-- A one-cut tree on reduced length can implement a distinction that
no finite raw tree implements on the full record space. -/
theorem separation (x : X) (k : ℕ) :
    ¬ ∃ t : Tree X Bool, ∀ r, run r t = decide (r.core ≤ k) := by
  rintro ⟨t, eq⟩
  have stable : Stable (fun r => run r t) := fun r => (eq _).trans (eq r).symm
  have h := (stable_raw_iff t).mp stable
  have same := (h ⟨k, 0, x⟩).trans (h ⟨k+1, 0, x⟩).symm
  simp [eq] at same
  omega

end Tree

end Rati.Bridge.OfferInvariance
