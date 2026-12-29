/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroups

/-!
# Coding sequences of allowed supports by safe constant prices

Stage `t` contributes a dyadic multiple of the indicator of an allowed
support, restricted to indices at least `t`. Each coordinate has a finite
sum, even over the rationals. A finite portfolio therefore sees just a
finite mixture of possible worlds with total weight at most one half.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset

namespace Coding

variable {S : Set (Finset ℕ)} {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]

abbrev Code (S : Set (Finset ℕ)) := ℕ → {F : Finset ℕ // Allowed S F}

def empty (full : Full S) : {F : Finset ℕ // Allowed S F} :=
  ⟨∅, {0}, full 0, empty_subset _⟩

def blank (base : S.Nonempty) : {F : Finset ℕ // Allowed S F} :=
  ⟨∅, by obtain ⟨A, hA⟩ := base; exact ⟨A, hA, empty_subset _⟩⟩

theorem zero_mem (base : S.Nonempty) (i : ℕ) : (0 : ℕ → R) ∈ (stream R S).atDay i := by
  obtain ⟨A, hA⟩ := base
  exact ⟨by simp, A, hA, fun _ _ => rfl⟩

def mass (R : Type*) [Field R] (t : ℕ) : R := (1 / 2 : R) ^ (t + 2)

def bump (R : Type*) [Field R] (t : ℕ) (F : Finset ℕ) (j : ℕ) : R :=
  if t ≤ j ∧ j ∈ F then mass R t else 0

def price (R : Type*) [Field R] (x : Code S) (j : ℕ) : R :=
  ∑ t ∈ range (j + 1), bump R t (x t).val j

theorem mass_pos (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R] (t : ℕ) :
    0 < mass R t := by unfold mass; positivity

private theorem total (n : ℕ) : ∑ t ∈ range n, mass R t ≤ 1 / 2 := by
  have eq : ∑ t ∈ range n, mass R t + (1 / 2 : R) ^ (n + 1) = 1 / 2 := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [sum_range_succ, mass, pow_succ _ (n + 1)]
      linarith
  exact (le_add_of_nonneg_right (by positivity)).trans_eq eq

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem truncate (x : Code S) {n j : ℕ} (hj : j < n) :
    price R x j = (∑ t ∈ range n, bump R t (x t).val) j := by
  rw [Finset.sum_apply, price]
  refine sum_subset (range_mono (show j + 1 ≤ n from hj)) fun t _ miss => ?_
  have late : ¬ t ≤ j := fun h => miss (mem_range.mpr (Nat.lt_succ_of_le h))
  simp [bump, late]

private theorem lower (x : Code S) (q : Portfolio ℕ R) (b : R)
    (low : ∀ w ∈ (stream R S).atDay 0, b ≤ value (eval w) q) (n : ℕ) :
    (∑ t ∈ range n, mass R t) * b ≤ value (∑ t ∈ range n, bump R t (x t).val) q := by
  induction n with
  | zero => simp [value_zero_left]
  | succ t ih =>
    let w (j : ℕ) : R := if t ≤ j ∧ j ∈ (x t).val then 1 else 0
    have mem : w ∈ (stream R S).atDay 0 := by
      obtain ⟨F, hf, sub⟩ := (x t).property
      refine ⟨fun j => ?_, F, hf, fun j hj => ?_⟩
      · unfold w
        split <;> simp
      simp [w, mt (@sub j) hj]
    have eq : bump R t (x t).val = mass R t • w := by
      funext j
      simp [bump, w]
    rw [sum_range_succ, sum_range_succ, value_add_left, eq, value_smul_left, add_mul]
    exact add_le_add ih (mul_le_mul_of_nonneg_left (low w mem) (mass_pos R t).le)

/-- The finite mixture uses only the persistent worlds. Symmetry controls
the upside even on additional worlds that may subsequently disappear. -/
theorem center_on {s : Set (ℕ → R)} (base : S.Nonempty)
    (kept : (stream R S).atDay 0 ⊆ s) (symm : ∀ w ∈ s, -w ∈ s) (x : Code S) :
    Centered s eval (price R x) 3 := by
  rw [centered_floor_iff]
  intro q b low w hw
  have nn : b ≤ 0 := by simpa [eval, value_zero_left] using low _ (kept (zero_mem base 0))
  have high : b ≤ value ((-1 : R) • w) q := by
    rw [neg_one_smul]
    exact low _ (symm w hw)
  rw [value_smul_left] at high
  let n := q.support.sup Nat.succ
  have eq : value (price R x) q = value (∑ t ∈ range n, bump R t (x t).val) q :=
    value_congr fun _ hj => truncate x (le_sup (f := Nat.succ) hj)
  have bound := (mul_le_mul_of_nonpos_right (total n) nn).trans
    (lower x q b (fun v hv => low v (kept hv)) n)
  rw [eq]
  change value w q - b ≤ _
  linarith

/-- Every code gives a safe static target with common depth three. -/
theorem center (full : Full S) (x : Code S) :
    Centered ((stream R S).atDay 0) eval (price R x) 3 := by
  refine center_on ⟨_, full 0⟩ Set.Subset.rfl ?_ x
  intro w hw
  obtain ⟨F, hf, off⟩ := hw.2
  exact ⟨fun j => by simpa using hw.1 j, F, hf, fun j hj => by simp [off j hj]⟩

/-- The same code is safe throughout a shrinking symmetric stream
containing every allowed world and bounded by the unit cube. -/
theorem safe_on {W : WorldStream (ℕ → R)} (base : S.Nonempty)
    (kept : ∀ i, (stream R S).atDay i ⊆ W.atDay i)
    (cube : ∀ i, ∀ w ∈ W.atDay i, ∀ j, |w j| ≤ 1)
    (symm : ∀ i, ∀ w ∈ W.atDay i, -w ∈ W.atDay i) (x : Code S) :
    IsLogicalInductorStream W eval Set.univ (fun _ => price R x) :=
  li_of_eventually_centered (N := 0) (K := 3)
    (fun j => ⟨1, fun w hw => cube 0 w hw j⟩)
    (fun i _ => center_on base (kept i) (symm i) x)

theorem safe (full : Full S) (x : Code S) :
    IsLogicalInductorStream (stream R S) eval Set.univ (fun _ => price R x) :=
  li_of_centered (center full x)

section
omit [LinearOrder R] [IsStrictOrderedRing R]

theorem local_price (x y : Code S) {k : ℕ} (same : ∀ j < k, x j = y j) :
    ∀ j < k, price R x j = price R y j := by
  intro j hj
  refine sum_congr rfl fun t ht => ?_
  rw [same t ((Nat.le_of_lt_succ (mem_range.mp ht)).trans_lt hj)]

def write (x : Code S) (k : ℕ) (F : {F : Finset ℕ // Allowed S F}) : Code S :=
  fun t => if t = k then F else x t

/-- Keep the rest of the sequence fixed, and turn just stage `k` on. -/
theorem write_price_of_nonempty (base : S.Nonempty) (x : Code S) (k : ℕ)
    (F : {F : Finset ℕ // Allowed S F}) :
    price R (write x k F) = price R (write x k (blank base)) + bump R k F.val := by
  funext j
  have eq (t : ℕ) : bump R t (write x k F t).val j =
      bump R t (write x k (blank base) t).val j + if k = t then bump R k F.val j else 0 := by
    by_cases h : t = k
    · subst t
      simp [write, blank, bump]
    simp [write, h, Ne.symm h]
  simp only [price, eq, sum_add_distrib, sum_ite_eq, mem_range, Nat.lt_succ_iff, Pi.add_apply]
  by_cases late : k ≤ j
  · rw [ite_eq_left late]
  simp [bump, late]

theorem write_price (full : Full S) (x : Code S) (k : ℕ)
    (F : {F : Finset ℕ // Allowed S F}) :
    price R (write x k F) = price R (write x k (empty full)) + bump R k F.val :=
  write_price_of_nonempty ⟨_, full 0⟩ x k F

end
end Coding
end Rati.LogicalInduction.Universal.Groups
