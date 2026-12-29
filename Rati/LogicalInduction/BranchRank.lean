/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.Branching

/-!
# The branching test for a uniform capital bound

A full binary tree of depth k may skip any stretch of public history
between splits. Its two children must share the entire history up to their
split, then give opposite answers. Different branches may split at different
dates. The largest such depth is exactly the optimal worst-case number of
online mistakes.

The proof uses the same larger-subtree idea as the standard optimal
algorithm for Littlestone dimension. Here the only possible next query
is the next bit of an actual prefix. Dates cannot be queried out of order.
-/

namespace Rati.LogicalInduction.Branching

variable {S T : Set Path} {x y : Path} {n k d : ℕ}

def version (S : Set Path) (x : Path) (n : ℕ) : Set Path :=
  {y ∈ S | Same y x n}

def child (S : Set Path) (x : Path) (n : ℕ) (b : Bool) : Set Path :=
  {y ∈ version S x n | y n = b}

/-- A full binary subtree of the indicated depth, allowing skipped dates. -/
inductive Splits : Set Path → ℕ → Prop where
  | leaf {S : Set Path} (live : S.Nonempty) : Splits S 0
  | fork {S : Set Path} {k : ℕ} (x : Path) (n : ℕ)
      (left : Splits (child S x n false) k)
      (right : Splits (child S x n true) k) : Splits S (k+1)

theorem Splits.mono (h : Splits S d) (sub : S ⊆ T) : Splits T d := by
  induction h generalizing T with
  | leaf live => exact .leaf (live.mono sub)
  | fork x n _ _ i j =>
    exact .fork x n (i fun _ h => ⟨⟨sub h.1.1, h.1.2⟩, h.2⟩)
      (j fun _ h => ⟨⟨sub h.1.1, h.1.2⟩, h.2⟩)

theorem Splits.down (h : Splits S d) (le : k ≤ d) : Splits S k := by
  induction h generalizing k with
  | leaf live => obtain rfl := Nat.eq_zero_of_le_zero le; exact .leaf live
  | @fork S j p n _ _ left right =>
    cases k with
    | zero => exact (left (Nat.zero_le j)).mono (fun _ h => h.1.1)
    | succ k =>
      exact .fork p n (left (Nat.le_of_succ_le_succ le)) (right (Nat.le_of_succ_le_succ le))

theorem Splits.live (h : Splits S d) : S.Nonempty := by
  cases h.down (Nat.zero_le d) with
  | leaf a => exact a

theorem errors_mono (f : Rule Bool) (x : Path) : Monotone (errors f x) :=
  monotone_nat_of_le_succ fun _ => by rw [errors_succ]; exact Nat.le_add_right ..

/-- The tree chooses the opposite answer at each split. Shared intermediate
bits might cause extra mistakes, so the result is a lower bound. -/
theorem Splits.force {f : Rule Bool} (h : Splits S d) (online : Online f)
    {m : ℕ} (shared : ∀ x ∈ S, ∀ y ∈ S, Same x y m) :
    ∃ x ∈ S, ∃ n, errors f x m + d ≤ errors f x n := by
  induction h generalizing m with
  | leaf live =>
    obtain ⟨x, hx⟩ := live
    exact ⟨x, hx, m, by simp⟩
  | @fork S k p i left right ih₁ ih₂ =>
    have le : m ≤ i := by
      obtain ⟨x, hx, e⟩ := left.live
      obtain ⟨y, hy, e'⟩ := right.live
      by_contra! lt
      have clash := shared x hx.1 y hy.1 i lt
      simp [e, e'] at clash
    have pre (b) (x) (hx : x ∈ child S p i b) (y) (hy : y ∈ child S p i b) :
        Same x y (i+1) :=
      (hx.1.2.trans hy.1.2.symm).next (hx.2.trans hy.2.symm)
    have branch : ∃ x ∈ child S p i (!(f p i)), ∃ n,
        errors f x (i+1) + k ≤ errors f x n := by
      cases tag : f p i
      · exact ih₂ (pre true)
      · exact ih₁ (pre false)
    obtain ⟨x, hx, n, high⟩ := branch
    have miss : f x i ≠ x i := by
      rw [online x p i hx.1.2, hx.2]
      cases f p i <;> decide
    rw [errors_succ, ite_eq_right miss] at high
    have early := errors_mono f x le
    exact ⟨x, hx.1.1, n, by omega⟩

/-- Prefer the child supporting a strictly deeper tree. The test works
unchanged for infinite families and chooses zero on a tie. -/
noncomputable def prefer (S : Set Path) : Rule Bool := by
  classical
  exact fun x n => decide (∃ k, Splits (child S x n true) k ∧ ¬Splits (child S x n false) k)

theorem prefer_iff (S : Set Path) (x : Path) (n : ℕ) :
    prefer S x n = true ↔
      ∃ k, Splits (child S x n true) k ∧ ¬Splits (child S x n false) k := by
  simp [prefer]

theorem prefer_online (S : Set Path) : Online (prefer S) := by
  intro x y n h
  have eq : child S x n = child S y n := by
    funext b
    ext z
    exact ⟨fun a => ⟨⟨a.1.1, a.1.2.trans h⟩, a.2⟩,
      fun a => ⟨⟨a.1.1, a.1.2.trans h.symm⟩, a.2⟩⟩
  apply Bool.eq_iff_iff.mpr
  rw [prefer_iff, prefer_iff, eq]

private theorem both (h : Splits (child S x n (x n)) k)
    (miss : prefer S x n ≠ x n) :
    Splits (child S x n false) k ∧ Splits (child S x n true) k := by
  classical
  cases b : x n with
  | false =>
    rw [b] at h
    rw [b] at miss
    obtain ⟨j, hj, lo⟩ := (prefer_iff S x n).mp (Bool.eq_true_of_not_eq_false miss)
    have le : k ≤ j := le_of_not_gt (fun lt => lo (h.down lt.le))
    exact ⟨h, hj.down le⟩
  | true =>
    rw [b] at h
    rw [b] at miss
    refine ⟨?_, h⟩
    by_contra bad
    exact miss ((prefer_iff S x n).mpr ⟨k, h, bad⟩)

/-- Each mistake contributes one full split *in addition* to everything
still possible after the mistake. -/
theorem splits_of_errors (h : Splits (version S x n) k) :
    Splits S (errors (prefer S) x n + k) := by
  induction n generalizing k with
  | zero => simpa using (h.mono (T := S) (fun _ hx => hx.1))
  | succ n ih =>
    rw [errors_succ, Nat.add_assoc]
    split
    · rw [Nat.zero_add]
      exact ih (h.mono fun _ hy => ⟨hy.1, hy.2.mono (Nat.le_succ n)⟩)
    · next miss =>
      have next : Splits (child S x n (x n)) k :=
        h.mono fun _ hy => ⟨⟨hy.1, hy.2.mono (Nat.le_succ n)⟩, hy.2 _ (Nat.lt_succ_self n)⟩
      obtain ⟨a, b⟩ := both next miss
      rw [Nat.add_comm 1 k]
      apply ih
      exact .fork x n (a.mono fun _ hy => ⟨⟨hy.1, hy.1.2⟩, hy.2⟩)
        (b.mono fun _ hy => ⟨⟨hy.1, hy.1.2⟩, hy.2⟩)

/-- The exact deterministic mistake threshold on any family. -/
theorem mistakes_iff :
    (∃ f : Rule Bool, Online f ∧ ∀ x ∈ S, ∀ n, errors f x n ≤ d) ↔ ¬Splits S (d+1) := by
  constructor
  · rintro ⟨f, online, cap⟩ tree
    obtain ⟨x, hx, n, hit⟩ := tree.force (m := 0) online (by
      intro x hx y hy i hi
      omega)
    simp only [errors_zero, Nat.zero_add] at hit
    exact (cap x hx n).not_gt hit
  intro no
  refine ⟨prefer S, prefer_online S, fun x hx n => ?_⟩
  by_contra! bad
  have live : (version S x n).Nonempty := ⟨x, hx, Same.refl x n⟩
  exact no ((splits_of_errors (Splits.leaf live)).down bad)

/-- Uniform unrestricted protection can be tested with neither prices nor a
candidate learner. The sole obstruction is trees of unbounded finite depth. -/
theorem uniform_iff_splits {R : Type*} [Field R] [LinearOrder R]
    [IsStrictOrderedRing R] [Archimedean R] :
    Uniform R S ↔ ∃ d, ¬Splits S (d+1) := by
  rw [uniform_iff]
  constructor
  · rintro ⟨f, d, online, ok⟩
    exact ⟨d, mistakes_iff.mp ⟨f, online, ok⟩⟩
  rintro ⟨d, h⟩
  obtain ⟨f, online, ok⟩ := mistakes_iff.mpr h
  exact ⟨f, d, online, ok⟩

end Rati.LogicalInduction.Branching
