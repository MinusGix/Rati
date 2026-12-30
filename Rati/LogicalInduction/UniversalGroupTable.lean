/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalGroupUniformPrice

/-!
# The exact threshold for replacing one quote at a time

On a safe constant target with truthful replies, each coordinate moves
at most once. The latest-reply table is safe exactly when finite sums
of absolute target prices are bounded. If allowed supports have unbounded
sizes, a single safe constant target violates this test. In the bounded
case the table handles moving targets and adversarial errors within the
probe radii.
-/

namespace Rati.LogicalInduction.Universal.Groups

open Finset
open Refresh

variable {R : Type*} [Field R] [LinearOrder R] [IsStrictOrderedRing R]
  {S : Set (Finset ℕ)} {p : ℕ → R}

private theorem first_le (i : ℕ) : Nat.pair (slot i) 0 ≤ i := by
  have inc : StrictMono (Nat.pair (slot i)) := fun _ _ h => Nat.pair_lt_pair_right _ h
  exact (inc.monotone (Nat.zero_le (Nat.unpair i).2)).trans_eq (Nat.pair_unpair i)

omit [LinearOrder R] [IsStrictOrderedRing R] in
private theorem table_entry (p : ℕ → R) (i j : ℕ) :
    table ((coordinates R).truthful (fun _ => p)) i j =
      if Nat.pair j 0 < i then p j else 0 := by
  induction i with
  | zero => simp [table]
  | succ i ih =>
    by_cases eq : j = slot i
    · subst j
      rw [latest, Probe.truthful_eq, ite_eq_left (Nat.lt_succ_of_le (first_le i))]
      simp [coordinates, Probe.questions, Probe.scan, slot]
    have ne : Nat.pair j 0 ≠ i := by
      intro same
      apply eq
      simp [slot, ← same]
    rw [table, Function.update_of_ne eq, ih]
    have iff : Nat.pair j 0 < i + 1 ↔ Nat.pair j 0 < i := by omega
    simp only [iff]

/-- At the first visit to coordinate `n`, exactly the coordinates below
`n` have already been charged, each at its full absolute price. -/
theorem table_cost (p : ℕ → R) (n : ℕ) :
    ∑ i ∈ range (Nat.pair n 0), cost ((coordinates R).truthful (fun _ => p)) i =
      ∑ j ∈ range n, |p j| := by
  let y := (coordinates R).truthful (fun _ => p)
  let first (j : ℕ) := Nat.pair j 0
  have inc : StrictMono first := fun _ _ h => Nat.pair_lt_pair_left 0 h
  have sub : (range n).image first ⊆ range (first n) := by
    intro i hi
    obtain ⟨j, hj, rfl⟩ := mem_image.mp hi
    exact mem_range.mpr (inc (mem_range.mp hj))
  have paid (i : ℕ) : cost y i =
      |p (slot i) - if first (slot i) < i then p (slot i) else 0| := by
    rw [cost, show table y i (slot i) = _ from table_entry p i (slot i)]
    have reply : y i = p (slot i) := by
      unfold y
      rw [Probe.truthful_eq]
      simp [coordinates, Probe.questions, Probe.scan, slot]
    rw [reply]
  have off (i : ℕ) (hi : i ∈ range (first n)) (miss : i ∉ (range n).image first) :
      cost y i = 0 := by
    have before : first (slot i) < first n := (first_le i).trans_lt (mem_range.mp hi)
    have ne : first (slot i) ≠ i :=
      fun eq => miss (mem_image.mpr ⟨_, mem_range.mpr (inc.lt_iff_lt.mp before), eq⟩)
    rw [paid, ite_eq_left (lt_of_le_of_ne (first_le i) ne), sub_self, abs_zero]
  rw [← sum_subset sub off, sum_image inc.injective.injOn]
  exact sum_congr rfl fun j _ => by simp [paid, first, slot]

variable [Archimedean R]

/-- Even on a safe static target the table must pay for every
coordinate separately, irrespective of which ones can move together. -/
theorem table_safe_iff (full : Full S)
    (safe : IsLogicalInductorStream (stream R S) eval Set.univ (fun _ => p)) :
    IsLogicalInductorStream (stream R S) eval Set.univ
      (table ((coordinates R).truthful (fun _ => p))) ↔
    FiniteCost (fun j => |p j|) := by
  let y := (coordinates R).truthful (fun _ => p)
  constructor
  · intro good
    obtain ⟨m, V, var⟩ := variation_of_li good
    have finite : FiniteCost (cost y) := by
      apply FiniteCost.of_tail (m := m) (d := 2 * V) (fun _ => abs_nonneg _)
      intro n hn
      have bound := var.scaled hn (live full n) (fun i => Finsupp.single (slot i) 1)
        zero_lt_two (fun i _ => coordinate S i (slot i))
      simpa only [tick, value_single, one_mul, latest, cost, y] using bound
    obtain ⟨B, bound⟩ := finite.2
    exact ⟨fun _ => abs_nonneg _, B, fun n => (table_cost p n).symm.le.trans (bound _)⟩
  rintro ⟨_, B, bound⟩
  have finite : FiniteVariation (stream R S) eval (table y) := by
    refine ⟨0, B, fun n _ _ T width => ?_⟩
    have sub : Ico 0 n ⊆ range (Nat.pair n 0) :=
      fun _ hi => mem_range.mpr ((mem_Ico.mp hi).2.trans_le (Nat.left_le_pair n 0))
    have cost_le : ∑ i ∈ Ico 0 n, cost y i ≤ B :=
      (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans
        ((table_cost p n).le.trans (bound n))
    refine (sum_le_sum ?_).trans cost_le
    intro i hi
    rw [tick, change, value_add_left, add_sub_cancel_left, value_single_left, abs_mul]
    exact mul_le_of_le_one_left (abs_nonneg _) (coefficient full (width i hi) _)
  refine (reconstruct (live full) safe
    (fun j => ⟨0, 2, zero_le_two, coordinate S 0 j⟩) finite ?_).1
  intro j m ε pos
  refine ⟨max m (Nat.pair j 0 + 1), le_max_left .., ?_⟩
  rw [show table y _ j = _ from table_entry p _ j,
    ite_eq_left ((Nat.lt_succ_self _).trans_le (le_max_right ..)), sub_self, abs_zero]
  exact pos.le

open Coding

/-- A single sequence of supports can force arbitrarily high first-quote
costs. At stage `t`, retain at least `t * 2^(t+2)` indices beyond the
initial segment of length `t`. Overlap between stages does no harm. -/
theorem table_unsafe (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] (full : Full S) (large : ¬ ∃ K : ℕ, ∀ F ∈ S, F.card ≤ K) :
    ∃ p : ℕ → R, IsLogicalInductorStream (stream R S) eval Set.univ (fun _ => p) ∧
      ¬ IsLogicalInductorStream (stream R S) eval Set.univ
        (table ((coordinates R).truthful (fun _ => p))) := by
  push Not at large
  choose A mem big using fun t => large (t + t * 2 ^ (t + 2))
  let x : Code S := fun t => ⟨A t, A t, mem t, Subset.rfl⟩
  refine ⟨price R x, Coding.safe full x, fun good => ?_⟩
  obtain ⟨_, B, bound⟩ := (table_safe_iff full (Coding.safe full x)).mp good
  obtain ⟨t, ht⟩ := exists_nat_gt B
  let F := A t \ range t
  have many : t * 2 ^ (t + 2) ≤ F.card := by
    refine le_trans ?_ (le_card_sdiff _ _)
    rw [card_range]
    have := big t
    omega
  have each (j : ℕ) (hj : j ∈ F) : mass R t ≤ |price R x j| := by
    obtain ⟨mem, late⟩ := mem_sdiff.mp hj
    have le : t ≤ j := le_of_not_gt (mt mem_range.mpr late)
    have eq : bump R t (x t).val j = mass R t := ite_eq_left ⟨le, mem⟩
    refine eq.ge.trans ((single_le_sum (f := fun i => bump R i (x i).val j) ?_
      (mem_range.mpr (Nat.lt_succ_of_le le))).trans (le_abs_self _))
    intro i _
    unfold bump
    split
    · exact (mass_pos R i).le
    exact le_rfl
  have sub : F ⊆ range (F.sup Nat.succ) := fun _ h => mem_range.mpr (le_sup (f := Nat.succ) h)
  apply ht.not_ge
  calc
    (t : R) = ((t : R) * 2 ^ (t + 2)) * mass R t := by
      rw [mass, div_pow, one_pow, mul_one_div, mul_div_cancel_right₀ _ (by positivity)]
    _ ≤ (F.card : R) * mass R t :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast many) (mass_pos R t).le
    _ = ∑ _j ∈ F, mass R t := by rw [sum_const, nsmul_eq_mul]
    _ ≤ ∑ j ∈ F, |price R x j| := sum_le_sum each
    _ ≤ B := (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => abs_nonneg _)).trans (bound _)

omit [Archimedean R] in
private theorem activity {K : ℕ} (cap : ∀ F ∈ S, F.card ≤ K) :
    ActivityBound (stream R S) eval ((K : R) + 1) := by
  refine ⟨by positivity, fun i w hw F => ?_⟩
  obtain ⟨unit, A, hA, off⟩ := hw
  calc
    ∑ j ∈ F, |eval w j| = ∑ j ∈ F ∩ A, |eval w j| := by
      symm
      refine sum_subset inter_subset_left fun j hj out => ?_
      have miss : j ∉ A := fun h => out (mem_inter.mpr ⟨hj, h⟩)
      simp [eval, off j miss]
    _ ≤ ∑ _j ∈ F ∩ A, (1 : R) := sum_le_sum fun j _ => unit j
    _ = ((F ∩ A).card : R) := by simp
    _ ≤ (K : R) := by exact_mod_cast (card_le_card inter_subset_right).trans (cap _ hA)
    _ ≤ (K : R) + 1 := le_add_of_nonneg_right zero_le_one

/-- Updating the latest reply one coordinate at a time decodes precisely
when the sizes of simultaneously active supports are uniformly bounded. -/
theorem table_decodes_iff (R : Type*) [Field R] [LinearOrder R] [IsStrictOrderedRing R]
    [Archimedean R] (full : Full S) :
    (coordinates R).Decodes (stream R S) eval table ↔
      ∃ K : ℕ, ∀ F ∈ S, F.card ≤ K := by
  constructor
  · intro dec
    by_contra large
    obtain ⟨p, safe, bad⟩ := table_unsafe R full large
    exact bad (dec.2 _ safe _ ((valid R).accepts _)).1
  rintro ⟨K, cap⟩
  exact decodes (activity cap) (fun _ _ width => coefficient full width) (live full)

end Rati.LogicalInduction.Universal.Groups
