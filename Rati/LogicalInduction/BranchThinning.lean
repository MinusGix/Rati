/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.BranchWindows

/-!
# Thinning separated dates into a trading schedule

Enumerate the dates in order and keep every third entry, choosing a
residue with unbounded total gap. The two extra waiting steps reduce the
relative radius by at least a factor of sixteen. This absorbs the factor
of five in the trading estimate and leaves half the gap as profit.
-/

namespace Rati.LogicalInduction.Branching.Display

open Finset

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {δ : ℕ → R} {a : ℕ → ℕ} {s : Set ℕ}

omit [LinearOrder R] [IsStrictOrderedRing R] in
theorem mass_range (g : ℕ → R) (mono : StrictMono a) (n : ℕ) :
    mass (Set.range a) g (a n) = ∑ i ∈ range n, g (a i) := by
  classical
  have dates : (range (a n)).filter (· ∈ Set.range a) = (range n).image a := by
    ext i
    simp only [mem_filter, mem_range, mem_image, Set.mem_range]
    constructor
    · rintro ⟨lt, j, rfl⟩
      exact ⟨j, mono.lt_iff_lt.mp lt, rfl⟩
    · rintro ⟨j, lt, rfl⟩
      exact ⟨mono lt, j, rfl⟩
  unfold mass
  simp only [Set.indicator, ← sum_filter, dates, sum_image mono.injective.injOn]

private theorem enumerate (h : ¬ Costed s (gap δ)) :
    ∃ a : ℕ → ℕ, StrictMono a ∧ Set.range a = s ∧
      ∀ B, ∃ n : ℕ, B < ∑ k ∈ range (3 * n), gap δ (a k) := by
  classical
  have inf : s.Infinite := by
    intro finite
    refine h ⟨∑ i ∈ finite.toFinset, gap δ i, fun n => ?_⟩
    simp only [mass, Set.indicator, ← sum_filter]
    exact sum_le_sum_of_subset_of_nonneg
      (fun i hi => finite.mem_toFinset.mpr (mem_filter.mp hi).2) (fun i _ _ => gap_nonneg δ i)
  let _ : Infinite s := inf.to_subtype
  let e := Nat.Subtype.orderIsoOfNat s
  let a := Subtype.val ∘ e
  have mono : StrictMono a := fun _ _ lt => e.strictMono lt
  have all : Set.range a = s := by
    unfold a
    rw [Set.range_comp, e.surjective.range_eq, Set.image_univ, Subtype.range_val]
  refine ⟨a, mono, all, fun B => ?_⟩
  obtain ⟨n, hn⟩ := not_forall.mp (fun b => h ⟨B, b⟩)
  refine ⟨n, (lt_of_not_ge hn).trans_le ?_⟩
  rw [← mass_range _ mono, all]
  have le : n ≤ a (3 * n) := le_trans (by omega : n ≤ 3 * n) (mono.id_le _)
  exact sum_le_sum_of_subset_of_nonneg (range_mono le) fun i _ _ =>
    Set.indicator_nonneg (fun j _ => gap_nonneg δ j) i

private theorem third (g : ℕ → R) (large : ∀ B, ∃ n : ℕ, B < ∑ i ∈ range (3 * n), g i) :
    ∃ j < 3, ∀ B, ∃ n, B < ∑ k ∈ range n, g (3 * k + j) := by
  have split (n : ℕ) : (∑ i ∈ range (3 * n), g i) =
      ∑ j ∈ range 3, ∑ k ∈ range n, g (3 * k + j) := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.mul_succ, sum_range_add, ih]
      simp_rw [sum_range_succ _ n, sum_add_distrib]
  by_contra! bad
  choose! B bound using bad
  obtain ⟨n, hn⟩ := large (∑ j ∈ range 3, B j)
  rw [split] at hn
  exact hn.not_ge (sum_le_sum fun j hj => bound j (mem_range.mp hj) n)

theorem schedule_of_not_finiteGaps (h : ¬ FiniteGaps δ) : ∃ a, Schedule δ a := by
  obtain ⟨s, fail⟩ := not_forall.mp h
  obtain ⟨sep, unbounded⟩ := not_imp.mp fail
  obtain ⟨a, mono, rfl, large⟩ := enumerate unbounded
  obtain ⟨j, _, diverge⟩ := third (fun i => gap δ (a i)) large
  refine ⟨fun k => a (3 * k + j), fun _ _ lt => mono (by omega), fun k => ?_, diverge⟩
  let i := 3 * k + j
  have first : a i < a (i + 1) := mono (Nat.lt_succ_self i)
  have enough := sep (a i) ⟨_, rfl⟩ (a (i + 1)) ⟨_, rfl⟩ first
  have extra : a (i + 1) - a i + 2 ≤ a (3 * (k + 1) + j) - a i := by
    have := mono (show i + 1 < i + 2 by omega)
    have := mono (show i + 2 < 3 * (k + 1) + j by unfold i; omega)
    omega
  have shrinks := pow_le_pow_of_le_one (show (0 : R) ≤ 1 / 4 by norm_num) (by norm_num) extra
  rw [pow_add] at shrinks
  change (5 / 3 : R) * (1 / 4 : R) ^ (a (3 * (k + 1) + j) - a i) ≤ gap δ (a i) / 2
  linarith [gap_nonneg δ (a i)]

theorem Schedule.not_finiteGaps (h : Schedule δ a) : ¬ FiniteGaps δ := by
  intro finite
  have sep : Separated δ (Set.range a) := by
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩ lt
    have le := h.1.monotone (show i + 1 ≤ j from h.1.lt_iff_lt.mp lt)
    have shrinks := pow_le_pow_of_le_one (show (0 : R) ≤ 1 / 4 by norm_num) (by norm_num)
      (Nat.sub_le_sub_right le (a i))
    have pos : (0 : R) < (1 / 4 : R) ^ (a (i + 1) - a i) := by positivity
    linarith [h.2.1 i]
  obtain ⟨B, bound⟩ := finite _ sep
  obtain ⟨n, hn⟩ := h.2.2 B
  rw [← mass_range _ h.1] at hn
  exact hn.not_ge (bound _)

end Rati.LogicalInduction.Branching.Display
