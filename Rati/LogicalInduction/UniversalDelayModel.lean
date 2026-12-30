/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDelayRatio
import Rati.LogicalInduction.UniversalDictionaryRead

/-!
# A dictionary that can report each claim, but never the entire language

There are two main rows of rational entries A and B. Row k+2 supplies
a bounded error term for the comparison A = c k * B. Worlds have
finitely many nonzero columns. All binary subseries of the differences
in the first two rows and of the comparison errors are therefore rational.

The learner sees individual entries, the two difference families, and
a noisy copy of every comparison family. Comparison k becomes exact on
day k. The full language also contains each exact version from the start.
-/

namespace Rati.LogicalInduction.Universal.Delayed

open Finset
open Rati.LogicalInduction.Universal.Dyadic (Claim)

noncomputable section

abbrev Table := ℕ → ℕ → ℚ
abbrev Series := ℕ × Claim
abbrev Book := (ℕ × ℕ) ⊕ Series
abbrev Full := Book ⊕ Series

/-- A row of adjacent differences or a row of comparison errors. -/
def signal (y : Table) (s j : ℕ) : ℚ :=
  match s with
  | 0 => y 0 (j+1) - y 0 j
  | 1 => y 1 (j+1) - y 1 j
  | k+2 => y 0 j - c k * y 1 j - r k * y (k+2) j

def raw (y : Table) (s : ℕ) (x : Claim) (n : ℕ) : ℚ :=
  ∑ j ∈ range n, if x j then signal y s j * r (j+1) else 0

/-- Row 1 is nonnegative. Its singletons will have a positive lower
price bound under every finite one-day depth. -/
structure Box (y : Table) : Prop where
  bound : ∀ a j, |y a j| ≤ 1
  nonneg : ∀ j, 0 ≤ y 1 j

def cut (y : Table) (n : ℕ) : Table := fun a j => if j < n then y a j else 0

theorem Box.cut {y : Table} (h : Box y) (n : ℕ) : Box (Delayed.cut y n) where
  bound a j := by unfold Delayed.cut; split <;> simp [h.bound a j]
  nonneg j := by unfold Delayed.cut; split <;> simp [h.nonneg j]

structure Scenario where
  size : ℕ
  data : Table
  bounded : Box data
  seen : Series → ℚ

def Scenario.entries (w : Scenario) : Table := cut w.data w.size

def Scenario.truth (w : Scenario) (t : Series) : ℚ :=
  raw w.entries t.1 t.2 w.size

/-- The error of any pending report is at most twelve. -/
def stream : WorldStream Scenario where
  atDay i := {w | (∀ t, |w.seen t - w.truth t| ≤ 12) ∧
    ∀ t : Series, t.1 ≤ i+2 → w.seen t = w.truth t}
  anti _ _ le _ h := ⟨h.1, fun t ht => h.2 t (ht.trans (Nat.add_le_add_right le _))⟩

/-- The dictionary only has access to the reported subseries. -/
def report (w : Scenario) : Book → ℚ
  | .inl (a, j) => w.entries a j
  | .inr t => w.seen t

def payoff (w : Scenario) : Full → ℚ
  | .inl b => report w b
  | .inr t => w.truth t

noncomputable def books (b : Book) : Portfolio Full ℚ := Finsupp.single (.inl b) 1

@[simp] theorem reduced : Dictionary.payoff payoff books = report := by
  funext w b
  simp [Dictionary.payoff, books, payoff]

def exactWorld (y : Table) (h : Box y) (n : ℕ) : Scenario :=
  ⟨n, y, h, fun t => raw (cut y n) t.1 t.2 n⟩

theorem possible (y : Table) (h : Box y) (n i : ℕ) :
    exactWorld y h n ∈ stream.atDay i := by
  exact ⟨fun _ => by simp [Scenario.truth,
    Scenario.entries, exactWorld], fun _ _ => rfl⟩

theorem zero_box : Box 0 := ⟨by simp, by simp⟩

theorem live (i : ℕ) : (stream.atDay i).Nonempty :=
  ⟨_, possible 0 zero_box 0 i⟩

theorem mass (n : ℕ) : ∑ j ∈ range n, r (j+1) = 1 - r n := by
  induction n with
  | zero => simp [r, Dyadic.radius]
  | succ n ih => rw [sum_range_succ, ih]; unfold r Dyadic.radius; rw [pow_succ]; ring

variable {y : Table} {w : Scenario} {i j n : ℕ}

theorem Box.signal_bound (h : Box y) (s j : ℕ) : |signal y s j| ≤ 3 := by
  match s with
  | 0 => exact (abs_sub ..).trans (by linarith [h.bound 0 (j+1), h.bound 0 j])
  | 1 => exact (abs_sub ..).trans (by linarith [h.bound 1 (j+1), h.bound 1 j])
  | k+2 =>
    have left : |c k * y 1 j| ≤ 1 := by
      rw [abs_mul]
      exact (mul_le_of_le_one_left (abs_nonneg _) (c_bound k)).trans (h.bound 1 j)
    have right : |r k * y (k+2) j| ≤ 1 := by
      rw [abs_mul, abs_of_pos (r_pos k)]
      exact (mul_le_of_le_one_left (abs_nonneg _) (r_le_one k)).trans (h.bound _ _)
    apply (abs_sub ..).trans
    linarith [h.bound 0 j, abs_sub (y 0 j) (c k * y 1 j)]

theorem Box.tail (h : Box y) (s : ℕ) (x : Claim) (le : i ≤ n) :
    |raw y s x n - raw y s x i| ≤ 3*r i := by
  let t (j : ℕ) : ℚ := if x j then signal y s j * r (j+1) else 0
  have eq : raw y s x n - raw y s x i = ∑ j ∈ Ico i n, t j := by
    rw [sub_eq_iff_eq_add']
    exact (sum_range_add_sum_Ico t le).symm
  rw [eq]
  apply (abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ j ∈ Ico i n, 3 * r (j+1) := by
      refine sum_le_sum fun j _ => ?_
      have pos := r_pos (j+1)
      unfold t
      split
      · rw [abs_mul, abs_of_pos pos]
        exact mul_le_mul_of_nonneg_right (h.signal_bound _ _) pos.le
      rw [abs_zero]
      positivity
    _ ≤ 3 * r i := by
      rw [← mul_sum]
      have lim := sum_range_add_sum_Ico (fun j => r (j+1)) le
      rw [mass, mass] at lim
      linarith [r_pos n]

theorem signal_late (w : Scenario) (s j : ℕ) (le : w.size ≤ j) :
    signal w.entries s j = 0 := by
  have zero (a k) (hk : j ≤ k) : w.entries a k = 0 := ite_eq_right (not_lt.mpr (le.trans hk))
  match s with
  | 0 => rw [signal, zero _ _ (Nat.le_succ _), zero _ _ le_rfl, sub_self]
  | 1 => rw [signal, zero _ _ (Nat.le_succ _), zero _ _ le_rfl, sub_self]
  | k+2 => simp only [signal, zero _ _ le_rfl, mul_zero, sub_self]

theorem truth_eq (w : Scenario) (t : Series) (le : w.size ≤ n) :
    w.truth t = raw w.entries t.1 t.2 n := by
  unfold raw Scenario.truth
  apply sum_subset (range_mono le)
  intro j _ hj
  simp [signal_late w _ j (le_of_not_gt (mt mem_range.mpr hj))]

theorem truth_tail (w : Scenario) (t : Series) (n : ℕ) :
    |w.truth t - raw w.entries t.1 t.2 n| ≤ 3*r n := by
  rw [truth_eq w t (le_max_left w.size n)]
  exact (w.bounded.cut _).tail _ _ (le_max_right ..)

theorem truth_bound (w : Scenario) (t : Series) : |w.truth t| ≤ 3 := by
  simpa [raw, r, Dyadic.radius] using truth_tail w t 0

theorem report_bound (hw : w ∈ stream.atDay i) (b : Book) : |report w b| ≤ 15 := by
  rcases b with ⟨a, j⟩ | t
  · exact ((w.bounded.cut _).bound a j).trans (by norm_num)
  change |w.seen t| ≤ 15
  linarith [abs_sub_abs_le_abs_sub (w.seen t) (w.truth t), hw.1 t, truth_bound w t]

theorem bounded (hw : w ∈ stream.atDay i) (x : Full) : |payoff w x| ≤ 15 := by
  rcases x with b | t
  · exact report_bound hw b
  exact (truth_bound w t).trans (by norm_num)

end
end Rati.LogicalInduction.Universal.Delayed
