/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalDelayModel

/-!
# Testing portfolio floors with infinite rational tables

A proposed vector of prices for the dictionary can be checked without
being a possible world. Its entries must lie in the box, its reports must
be bounded, and each active series must be approximated by its own finite
truncations. Truncating the whole table then approximates the proposed
vector on any finite portfolio, even for adjacent differences at the
truncation boundary.
-/

namespace Rati.LogicalInduction.Universal.Delayed

open Finset
open Rati.LogicalInduction.Universal.Dyadic (Claim)

noncomputable section

variable {i j n : ℕ} {w : Scenario} {p : Book → ℚ} {x : Claim} {y : Table}

def table (p : Book → ℚ) : Table := fun a j => p (.inl (a, j))

@[simp] theorem table_report (w : Scenario) : table (report w) = w.entries := rfl

/-- Enough for all certified lower bounds at date i. -/
structure Adherent (i : ℕ) (p : Book → ℚ) : Prop where
  box : Box (table p)
  small : ∀ t, |p (.inr t)| ≤ 5
  approx : ∀ t : Series, t.1 ≤ i + 2 → ∀ n, |raw (table p) t.1 t.2 n - p (.inr t)| ≤ 3*r n

private def sample (i : ℕ) (p : Book → ℚ) (h : Adherent i p) (n : ℕ) : Scenario :=
  ⟨n, table p, h.box, fun t =>
    if t.1 ≤ i + 2 then raw (cut (table p) n) t.1 t.2 n else p (.inr t)⟩

private theorem sample_live (h : Adherent i p) (n : ℕ) : sample i p h n ∈ stream.atDay i := by
  have eq (t) : (sample i p h n).seen t =
      if t.1 ≤ i + 2 then (sample i p h n).truth t else p (.inr t) := rfl
  refine ⟨fun t => ?_, fun t ht => by rw [eq, ite_eq_left ht]⟩
  rw [eq]
  split
  · norm_num
  apply (abs_sub ..).trans
  linarith [h.small t, truth_bound (sample i p h n) t]

/-- The first n terms of any series use at most n+1 columns. -/
theorem raw_cut (y : Table) (t : Series) (le : n < j) :
    raw (cut y j) t.1 t.2 n = raw y t.1 t.2 n := by
  apply sum_congr rfl
  intro k hk
  have lt : k+1 < j := (Nat.succ_le_of_lt (mem_range.mp hk)).trans_lt le
  have small : k < j := (mem_range.mp hk).trans le
  have same : signal (cut y j) t.1 k = signal y t.1 k := by
    match t.1 with
    | 0 | 1 | _+2 => simp only [signal, cut, ite_eq_left lt, ite_eq_left small]
  rw [same]

private theorem sample_close (h : Adherent i p) (b : Book) (ε : ℚ) (pos : 0 < ε) :
    ∃ m, ∀ j ≥ m, |report (sample i p h j) b - p b| ≤ ε := by
  rcases b with ⟨a, k⟩ | t
  · refine ⟨k+1, fun j hj => ?_⟩
    change |cut (table p) j a k - table p a k| ≤ _
    rw [cut, ite_eq_left (show k < j from hj), sub_self, abs_zero]
    exact pos.le
  by_cases late : t.1 ≤ i+2
  · obtain ⟨m, small⟩ := exists_pow_lt_of_lt_one
      (by positivity : 0 < ε / 6) (by norm_num : (1/2 : ℚ) < 1)
    change r m < ε/6 at small
    refine ⟨m+1, fun j hj => ?_⟩
    let w := sample i p h j
    have eq : report w (.inr t) = w.truth t := (sample_live h j).2 t late
    rw [eq]
    have pre : raw w.entries t.1 t.2 m = raw (table p) t.1 t.2 m :=
      raw_cut (table p) t hj
    have lim := truth_tail w t m
    rw [pre] at lim
    exact (abs_sub_le _ _ _).trans
      ((add_le_add lim (h.approx t late m)).trans (by linarith))
  exact ⟨0, fun _ _ => by simpa [report, sample, late] using pos.le⟩

theorem Adherent.respects (h : Adherent i p) : Respects (stream.atDay i) report p := by
  intro q b low _
  by_contra! bad
  obtain ⟨m, near⟩ := portfolio_of_claims (P := fun n => report (sample i p h n))
    (Q := fun _ => p) (sample_close h) q _ (half_pos (sub_pos.mpr bad))
  linarith [(abs_le.mp (near m le_rfl)).2, low _ (sample_live h m)]

end
end Rati.LogicalInduction.Universal.Delayed
