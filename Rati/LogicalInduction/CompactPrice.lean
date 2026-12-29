/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactPriceGate
import Rati.LogicalInduction.CompactReads

/-!
# Two independent obstructions to simultaneous finite tests

The same countable family construction separates two hypotheses.
A single unrestricted quote can encode an arbitrarily large index.
With binary quotes a whole row can do so too, if an order can depend
on that row without a finite witness. In both examples all tested
traders can be switched off forever, and the loss floor is uniform.
-/

namespace Rati.LogicalInduction.Compact.Price

open Finset OpenFrontier
open Universal.Effective.Reader (UnitPrices)

variable {P Q : Path} {i n : ℕ}

/-- Every quote except possibly the one at `(0,j)` is zero. -/
def pulse (j : ℕ) (x : ℚ) : Path := fun n k => if n = 0 ∧ k = j then x else 0

private theorem pulse_unit (j : ℕ) {x : ℚ} (lo : 0 ≤ x) (hi : x ≤ 1) :
    UnitPrices (pulse j x) := by
  intro n k
  unfold pulse
  split
  · exact ⟨lo, hi⟩
  exact ⟨le_rfl, zero_le_one⟩

/-- The reduced denominator of one price selects the trader. -/
def denominator : Selector := fun row => (row 0).den - 1

/-- One finite set of observations at each date works simultaneously
for all traders and all paths. -/
theorem diagonal (same : ∀ j ≤ n, P j j = Q j j) :
    family denominator i P n = family denominator i Q n := by
  have eq : denominator (P 0) = denominator (Q 0) := by
    unfold denominator
    rw [same 0 (Nat.zero_le _)]
  rw [family, family, eq]
  split
  · exact active_congr same
  rfl

theorem finite_read (i : ℕ) (P : Path) (n : ℕ) :
    ∃ s : Finset (ℕ × ℕ), ∀ Q : Path, (∀ c ∈ s, P c.1 c.2 = Q c.1 c.2) →
      family denominator i P n = family denominator i Q n := by
  refine ⟨(range (n + 1)).image fun j => (j,j), fun Q same => diagonal fun j hj => ?_⟩
  exact same (j,j) (mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le hj), rfl⟩)

/-- Every proper subfamily can be switched off. Only the very first
price needs to range over infinitely many values. -/
theorem omit_denominator (m : ℕ) :
    ∃ P : Path, UnitPrices P ∧ (∀ n j, (n,j) ≠ (0,0) → P n j = 0) ∧
      ∀ i ≠ m, family denominator i P = 0 := by
  let x := ((m + 1 : ℕ) : ℚ)⁻¹
  have one : (1 : ℚ) ≤ ((m + 1 : ℕ) : ℚ) := by exact_mod_cast Nat.succ_pos m
  have pick : denominator (pulse 0 x 0) = m := by
    simp only [denominator, pulse, true_and, ite_true, x,
      Rat.inv_natCast_den_of_pos (Nat.succ_pos m)]
    rfl
  refine ⟨pulse 0 x, pulse_unit _ (by unfold x; positivity) (inv_le_one_of_one_le₀ one),
    fun n j miss => ?_, fun _ hi => off (pick.trans_ne hi.symm)⟩
  exact ite_eq_right fun eq => miss (Prod.ext eq.1 eq.2)

theorem finite_denominator (F : Finset ℕ) :
    ∃ P : Path, UnitPrices P ∧ (∀ n j, (n,j) ≠ (0,0) → P n j = 0) ∧
      ∀ i ∈ F, family denominator i P = 0 := by
  obtain ⟨P, prices, rest, test⟩ := omit_denominator (F.sup id + 1)
  exact ⟨P, prices, rest, fun i hi => test i (Nat.lt_succ_of_le (le_sup (f := id) hi)).ne⟩

/-- Restoring a finite menu on just this one cell already makes a
finite obstruction visible, with all other quotes unrestricted. -/
theorem finite_menu (menu : Finset ℚ) :
    ∃ F : Finset ℕ, ∀ P : Path, UnitPrices P → P 0 0 ∈ menu →
      ∃ i ∈ F, ExploitsStream bits bitPayoff P (family denominator i P) := by
  refine ⟨menu.image fun x => x.den - 1, fun P prices quote => ?_⟩
  exact ⟨denominator (P 0), mem_image.mpr ⟨_, quote, rfl⟩, (exploits_iff _ _ prices).mpr rfl⟩

open Classical in
/-- The first unit quote selects a positive index. Certifying the
default answer would require ruling out a unit quote everywhere. -/
noncomputable def firstOne : Selector := fun row =>
  if hit : ∃ j, row j = 1 then Nat.find hit + 1 else 0

theorem firstOne_pulse (j : ℕ) : firstOne (pulse j 1 0) = j + 1 := by
  classical
  have hit : ∃ k, pulse j 1 0 k = 1 := ⟨j, by simp [pulse]⟩
  rw [firstOne, dite_eq_left hit]
  have eq := Nat.find_spec hit
  simpa [pulse] using eq

private theorem binary (j n k : ℕ) : pulse j 1 n k ∈ ({0,1} : Finset ℚ) := by
  unfold pulse
  split <;> simp

/-- The default trader is selected by an all-zero row and each other
trader by a single unit quote at a suitable position. -/
theorem omit_firstOne (m : ℕ) :
    ∃ P : Path, UnitPrices P ∧ (∀ n j, P n j ∈ ({0,1} : Finset ℚ)) ∧
      ∀ i ≠ m, family firstOne i P = 0 := by
  cases m with
  | zero =>
    have pick : firstOne ((0 : Path) 0) = 0 := by simp [firstOne]
    exact ⟨0, fun _ _ => ⟨le_rfl, zero_le_one⟩, by simp,
      fun _ hi => off (pick.trans_ne hi.symm)⟩
  | succ j =>
    exact ⟨pulse j 1, pulse_unit _ zero_le_one le_rfl, binary _,
      fun _ hi => off ((firstOne_pulse j).trans_ne hi.symm)⟩

/-- Every finite test passes arbitrarily close to the zero market
in the topology of exact agreement on finitely many cells. Trader
zero exploits the zero market itself. -/
theorem finite_near_zero (F : Finset ℕ) (s : Finset (ℕ × ℕ)) :
    ∃ Q : Path, UnitPrices Q ∧ (∀ d j, Q d j ∈ ({0,1} : Finset ℚ)) ∧
      (∀ d > 0, Q d = 0) ∧ (∀ c ∈ s, (0 : Path) c.1 c.2 = Q c.1 c.2) ∧
      ∀ i ∈ F, family firstOne i Q = 0 := by
  let j := max (s.sup Prod.snd) (F.sup id) + 1
  refine ⟨pulse j 1, pulse_unit _ zero_le_one le_rfl, binary _, fun d hd => ?_,
    fun c hc => ?_, fun i hi => off ?_⟩
  · funext k
    simp [pulse, hd.ne']
  · have lt : c.2 < j := Nat.lt_succ_of_le (le_max_of_le_left (le_sup (f := Prod.snd) hc))
    simp [pulse, lt.ne]
  rw [firstOne_pulse]
  have lt : i < j := Nat.lt_succ_of_le (le_max_of_le_right (le_sup (f := id) hi))
  exact (Nat.lt_succ_of_lt lt).ne'

/-- Every finite test can use prices from the same two-element menu
on every cell, with just one nonzero cell in total. -/
theorem finite_firstOne (F : Finset ℕ) :
    ∃ P : Path, UnitPrices P ∧ (∀ n j, P n j ∈ ({0,1} : Finset ℚ)) ∧
      ∀ i ∈ F, family firstOne i P = 0 := by
  obtain ⟨P, prices, menu, _, _, test⟩ := finite_near_zero F ∅
  exact ⟨P, prices, menu, test⟩

/-- At the all-zero market the default trader makes an order which
no finite observation can certify, even among binary price paths.
The alternative path agrees on every date after the initial row. -/
theorem not_finite_read :
    ∃ n : ℕ, ∀ s : Finset (ℕ × ℕ), ∃ Q : Path, UnitPrices Q ∧
      (∀ d j, Q d j ∈ ({0,1} : Finset ℚ)) ∧
      (∀ d > 0, Q d = 0) ∧ (∀ c ∈ s, (0 : Path) c.1 c.2 = Q c.1 c.2) ∧
      family firstOne 0 0 n ≠ family firstOne 0 Q n := by
  have prices : UnitPrices (0 : Path) := fun _ _ => ⟨le_rfl, zero_le_one⟩
  have gain := (exploits_iff firstOne 0 prices).mpr (by simp [firstOne])
  have nonzero : ∃ n, family firstOne 0 0 n ≠ 0 := by
    by_contra! none
    obtain ⟨n, w, _, high⟩ := gain.2 0
    simp [worldProfit, dayProfit, none] at high
  obtain ⟨n, trade⟩ := nonzero
  refine ⟨n, fun s => ?_⟩
  obtain ⟨Q, unit, menu, rest, agree, test⟩ := finite_near_zero {0} s
  refine ⟨Q, unit, menu, rest, agree, ?_⟩
  rw [test _ (mem_singleton_self _)]
  exact trade

/-- Each order in the first example has the finite-read property. -/
theorem reads_denominator (i n : ℕ) :
    Reads (fun x : ℕ × ℕ → ℚ => family denominator i (Function.curry x) n) := by
  intro x
  obtain ⟨s, stable⟩ := finite_read i (Function.curry x) n
  exact ⟨s, fun y same => stable (Function.curry y) same⟩

private theorem firstOne_succ (row : ℕ → ℚ) (i : ℕ) :
    firstOne row = i + 1 ↔ row i = 1 ∧ ∀ j < i, row j ≠ 1 := by
  classical
  unfold firstOne
  split
  next hit =>
    rw [Nat.succ.injEq]
    constructor
    · rintro rfl
      exact ⟨Nat.find_spec hit, fun _ lt => Nat.find_min hit lt⟩
    rintro ⟨yes, none⟩
    exact le_antisymm (Nat.find_min' hit yes)
      (le_of_not_gt fun lt => none _ lt (Nat.find_spec hit))
  next miss =>
    exact iff_of_false (Nat.succ_ne_zero _).symm (fun ok => miss ⟨i, ok.1⟩)

/-- All the positive indices in the second example are finite readers.
Just one member needs the ability to inspect the entire initial row. -/
theorem reads_firstOne_succ (i n : ℕ) :
    Reads (fun x : ℕ × ℕ → ℚ => family firstOne (i + 1) (Function.curry x) n) := by
  intro x
  let row := (range (i + 1)).image (fun j => (0,j))
  let diag := (range (n + 1)).image (fun j => (j,j))
  refine ⟨row ∪ diag, fun y eq => ?_⟩
  have obs (j) (le : j ≤ i) : x (0,j) = y (0,j) :=
    eq _ (mem_union_left _ (mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le le), rfl⟩))
  have same : firstOne (Function.curry x 0) = i + 1 ↔ firstOne (Function.curry y 0) = i + 1 := by
    rw [firstOne_succ, firstOne_succ]
    exact and_congr (by change x (0,i) = 1 ↔ y (0,i) = 1; rw [obs i le_rfl])
      (forall_congr' fun j => forall_congr' fun lt => by
        change x (0,j) ≠ 1 ↔ y (0,j) ≠ 1
        rw [obs j lt.le])
  by_cases yes : firstOne (Function.curry x 0) = i + 1
  · simp only [family, ite_eq_left yes, ite_eq_left (same.mp yes)]
    exact active_congr fun j le => eq (j,j) (mem_union_right _
      (mem_image.mpr ⟨j, mem_range.mpr (Nat.lt_succ_of_le le), rfl⟩))
  simp only [family, ite_eq_right yes, ite_eq_right (mt same.mpr yes)]

theorem not_reads_firstOne :
    ∃ n, ¬ Reads (fun x : ℕ × ℕ → ℚ => family firstOne 0 (Function.curry x) n) := by
  obtain ⟨n, miss⟩ := not_finite_read
  refine ⟨n, fun finite => ?_⟩
  obtain ⟨s, stable⟩ := finite 0
  obtain ⟨Q, _, _, _, same, different⟩ := miss s
  exact different (stable (Function.uncurry Q) same)

end Rati.LogicalInduction.Compact.Price
