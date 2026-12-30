/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroups

/-!
# Uniform variation on a cylinder of inputs

A countable collection of closed tests covers all sequences of discrete
symbols. One test must hold on every continuation of a finite prefix.
Here a failed variation budget has a finite witness, and local dependence
lets us preserve that witness just by fixing a prefix.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

variable {α : Type*}

/-- The elementary countable closed-cover argument for discrete sequences. -/
private theorem cylinder (start : ℕ → α) (test : ℕ → (ℕ → α) → Prop)
    (cover : ∀ x, ∃ i, test i x)
    (closed : ∀ i x, ¬ test i x → ∃ k, ∀ y, (∀ j < k, x j = y j) → ¬ test i y) :
    ∃ (i : ℕ) (x : ℕ → α) (k : ℕ), ∀ y, (∀ j < k, x j = y j) → test i y := by
  by_contra! thin
  have extend (i : ℕ) (x : ℕ → α) (k : ℕ) :
      ∃ (y : ℕ → α) (l : ℕ), k < l ∧ (∀ j < k, x j = y j) ∧
        ∀ z, (∀ j < l, y j = z j) → ¬ test i z := by
    obtain ⟨y, same, bad⟩ := thin i x k
    obtain ⟨m, miss⟩ := closed i y bad
    refine ⟨y, max (k + 1) m, le_max_left (k + 1) m, same, fun z eq => ?_⟩
    exact miss z fun j hj => eq j (hj.trans_le (le_max_right ..))
  choose next len later same miss using extend
  let stage : ℕ → (ℕ → α) × ℕ :=
    Nat.rec (start, 0) fun i p => (next i p.1 p.2, len i p.1 p.2)
  have inc : StrictMono (fun i => (stage i).2) :=
    strictMono_nat_of_lt_succ fun i => later i (stage i).1 (stage i).2
  have frozen (i j : ℕ) (hj : j < (stage i).2) (n : ℕ) (hn : i ≤ n) :
      (stage i).1 j = (stage n).1 j := by
    induction n, hn using Nat.le_induction with
    | base => rfl
    | succ n hn ih =>
      exact ih.trans (same n (stage n).1 (stage n).2 j (hj.trans_le (inc.monotone hn)))
  let x (j : ℕ) := (stage (j + 1)).1 j
  have fits (i j : ℕ) (hj : j < (stage i).2) : (stage i).1 j = x j := by
    rcases le_total i (j + 1) with le | le
    · exact frozen i j hj _ le
    exact (frozen (j + 1) j (inc.id_le _) i le).symm
  obtain ⟨i, pass⟩ := cover x
  exact miss i (stage i).1 (stage i).2 x (fits (i + 1)) pass

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R] [Archimedean R]
  {S : Set (Finset ℕ)}

/-- A fixed start and bound for all coordinate changes, uniform on one
cylinder. Both can depend on the learner and on the chosen cylinder. -/
theorem uniform_on_prefix_of_width {W : WorldStream (ℕ → R)}
    (live : ∀ i, (W.atDay i).Nonempty)
    (width : ∀ i j, Spread (W.atDay i) eval (Finsupp.single j 1) 2)
    (start : ℕ → α) (L : (ℕ → α) → Market ℕ R)
    (depends : ∀ x i, ∃ k, ∀ y, (∀ j < k, x j = y j) → L x i = L y i)
    (safe : ∀ x, IsLogicalInductorStream W eval Set.univ (L x)) :
    ∃ (x : ℕ → α) (k m : ℕ) (B : R), ∀ y, (∀ j < k, x j = y j) →
      ∀ n ≥ m, ∀ f : ℕ → ℕ,
        ∑ i ∈ Ico m n, |L y (i + 1) (f i) - L y i (f i)| ≤ B := by
  let test (a : ℕ) (x : ℕ → α) :=
    ∀ n ≥ (Nat.unpair a).1, ∀ f : ℕ → ℕ,
      ∑ i ∈ Ico (Nat.unpair a).1 n, |L x (i + 1) (f i) - L x i (f i)| ≤ ((Nat.unpair a).2 : R)
  have cover (x) : ∃ a, test a x := by
    obtain ⟨m, V, var⟩ := variation_of_li (safe x)
    obtain ⟨b, big⟩ := exists_nat_gt (2 * V)
    refine ⟨Nat.pair m b, ?_⟩
    simp only [test, Nat.unpair_pair]
    intro n hn f
    have h := var.scaled hn (live n) (fun i => Finsupp.single (f i) 1)
      zero_lt_two (fun i _ => width i (f i))
    simpa only [tick, value_single, one_mul] using h.trans big.le
  have closed (a x) (fail : ¬ test a x) :
      ∃ k, ∀ y, (∀ j < k, x j = y j) → ¬ test a y := by
    unfold test at fail
    push Not at fail
    obtain ⟨n, hn, f, bad⟩ := fail
    choose len same using depends x
    refine ⟨(range (n + 1)).sup len, fun y eq pass => ?_⟩
    have agree (i : ℕ) (hi : i ≤ n) : L x i = L y i :=
      same i y fun j hj => eq j
        (hj.trans_le (le_sup (f := len) (mem_range.mpr (Nat.lt_succ_of_le hi))))
    apply bad.not_ge
    refine le_trans (le_of_eq (sum_congr rfl ?_)) (pass n hn f)
    intro i hi
    have lt := (mem_Ico.mp hi).2
    rw [agree i lt.le, agree (i + 1) lt]
  obtain ⟨a, x, k, bound⟩ := cylinder start test cover closed
  exact ⟨x, k, (Nat.unpair a).1, (Nat.unpair a).2, bound⟩

theorem uniform_on_prefix (full : Full S) (start : ℕ → α) (L : (ℕ → α) → Market ℕ R)
    (depends : ∀ x i, ∃ k, ∀ y, (∀ j < k, x j = y j) → L x i = L y i)
    (safe : ∀ x, IsLogicalInductorStream (stream R S) eval Set.univ (L x)) :
    ∃ (x : ℕ → α) (k m : ℕ) (B : R), ∀ y, (∀ j < k, x j = y j) →
      ∀ n ≥ m, ∀ f : ℕ → ℕ,
        ∑ i ∈ Ico m n, |L y (i + 1) (f i) - L y i (f i)| ≤ B :=
  uniform_on_prefix_of_width (live full) (coordinate S) start L depends safe

end Rati.LogicalInduction.Universal.Groups
