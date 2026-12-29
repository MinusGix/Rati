/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.ExposureSelections
import Rati.LogicalInduction.OpenFrontier

/-!
# Tests of the menu criterion

One fixed stream of bit revelations has two different capacity thresholds.
We also distinguish simultaneous mistakes in one world from separate
witnesses to the uncertainty of many individual claims.
-/

namespace Rati.LogicalInduction.Exposure.Examples

open Menu OpenFrontier

def today (n : ℕ) : Set ℕ := {n}
def future (n : ℕ) : Set ℕ := {x | n ≤ x}

private def yes : Market ℕ ℚ := fun _ _ => 1

private def frontier (N : ℕ) (i : ℕ) : Bool := decide (i < N)

private theorem live (N : ℕ) : frontier N ∈ bits.atDay N :=
  fun _ h => by simp [frontier, h]

private theorem bit_test (M : Menu ℕ ℚ) {K : Rules ℕ ℚ} (fit : M.Fits K) :
    (∃ P, IsLogicalInductorStream bits bitPayoff K.traders P) ↔
      ∃ B : ℚ, ∀ N, ∀ w ∈ bits.atDay N,
        (∑ i ∈ M.openDays bitPayoff yes w N, M.volume i) ≤ B := by
  apply fit.binary_iff
  · intro w _ x
    unfold bitPayoff
    split <;> simp
  · exact fun _ _ _ => Or.inr rfl
  · intro _ x _
    exact ⟨x+1, fun w hw => by simp [bitPayoff, yes, hw x (Nat.lt_succ_self x)]⟩

/-- Listing only today's bit makes the largest one-day order decisive. -/
theorem today_iff {M : Menu ℕ ℚ} (menu : M.listed = today)
    {K : Rules ℕ ℚ} (fit : M.Fits K) :
    (∃ P, IsLogicalInductorStream bits bitPayoff K.traders P) ↔
      ∃ B, ∀ n, M.volume n ≤ B := by
  rw [bit_test M fit]
  constructor
  · rintro ⟨B, hb⟩
    refine ⟨B, fun n => le_trans ?_ (hb n _ (live n))⟩
    apply Finset.single_le_sum (fun i _ => M.nonneg i)
    exact mem_openDays.mpr ⟨le_rfl, n, by simp [menu, today], by simp [bitPayoff, frontier, yes]⟩
  · rintro ⟨B, hb⟩
    refine ⟨B, fun N w hw => ?_⟩
    have sub : M.openDays bitPayoff yes w N ⊆ {N} := by
      intro i hi
      obtain ⟨h, x, hx, bad⟩ := mem_openDays.mp hi
      obtain rfl : x = i := by simpa [menu, today] using hx
      rw [Finset.mem_singleton]
      exact h.eq_or_lt.resolve_right fun lt => bad (by simp [bitPayoff, yes, hw _ lt])
    exact (Finset.sum_le_sum_of_subset_of_nonneg sub (fun i _ _ => M.nonneg i)).trans
      (by simpa using hb N)

/-- One still-false frontier bit can be traded *every* day. Listing all
future bits makes the total volume over all dates decisive. -/
theorem future_iff {M : Menu ℕ ℚ} (menu : M.listed = future)
    {K : Rules ℕ ℚ} (fit : M.Fits K) :
    (∃ P, IsLogicalInductorStream bits bitPayoff K.traders P) ↔
      ∃ B, ∀ N, (∑ i ∈ Finset.range (N+1), M.volume i) ≤ B := by
  rw [bit_test M fit]
  constructor
  · rintro ⟨B, hb⟩
    refine ⟨B, fun N => le_trans ?_ (hb N _ (live N))⟩
    apply Finset.sum_le_sum_of_subset_of_nonneg _ (fun i _ _ => M.nonneg i)
    intro i hi
    have h := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    exact mem_openDays.mpr ⟨h, N, by rwa [menu], by simp [bitPayoff, frontier, yes]⟩
  · rintro ⟨B, hb⟩
    exact ⟨B, fun N _ _ => (Finset.sum_le_sum_of_subset_of_nonneg
      (fun _ hi => Finset.mem_range.mpr (Nat.lt_succ_of_le (mem_openDays.mp hi).1))
      (fun i _ _ => M.nonneg i)).trans (hb N)⟩

example : ∃ P, IsLogicalInductorStream bits bitPayoff (oneShare today ℚ).full.traders P :=
  (today_iff rfl (oneShare today ℚ).fits_full).mpr ⟨1, fun _ => le_rfl⟩

/-- Even the class that can choose only one claim per date is too rich. -/
example : ¬ ∃ P, IsLogicalInductorStream bits bitPayoff (oneShare future ℚ).single.traders P := by
  rw [future_iff rfl (oneShare future ℚ).fits_single]
  rintro ⟨B, hb⟩
  obtain ⟨n, hn⟩ := exists_nat_gt B
  have h := hb n
  simp [oneShare] at h
  linarith

/-- Each world names a single possible exception. Exception `m` is ruled
out on day `2*m+1`. No world survives all the revelations. -/
def exceptions : WorldStream ℕ where
  atDay n := {m | n ≤ 2*m}
  anti _ _ h _ hw := h.trans hw

def exceptAt (m i : ℕ) : ℚ := if i = m then 0 else 1

example : exceptions.limit = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro m hm
  exact (Nat.lt_succ_self (2*m)).not_ge (exceptions.limit_subset (2*m+1) hm)

/-- At day `2*k`, all `k+1` listings in the second half remain individually open. -/
theorem still_open (k : ℕ) :
    ∀ i ∈ Finset.Icc k (2*k), ∃ w ∈ exceptions.atDay (2*k), exceptAt w i = 0 := by
  intro i hi
  exact ⟨i, Nat.mul_le_mul_left 2 (Finset.mem_Icc.mp hi).1, by simp [exceptAt]⟩

/-- Yet no single world can falsify more than one listing. -/
theorem exceptions_protected :
    ∃ P, (∀ n x, 0 ≤ P n x ∧ P n x ≤ 1) ∧
      IsLogicalInductorStream exceptions exceptAt (oneShare today ℚ).full.traders P := by
  apply (unit_true_iff today ?_ ?_).mpr
  · refine ⟨1, fun N m _ => ?_⟩
    have sub : falseDates today exceptAt m N ⊆ {m} := by
      intro i hi
      obtain ⟨_, x, hx, bad⟩ := mem_falseDates.mp hi
      obtain rfl : x = i := hx
      simpa [exceptAt] using bad
    simpa using Finset.card_le_card sub
  · intro w _ x
    unfold exceptAt
    split <;> simp
  · intro _ x _
    refine ⟨2*x+1, fun m hm => ?_⟩
    change 2*x+1 ≤ 2*m at hm
    simp [exceptAt, show x ≠ m by omega]

/-- All claims pay zero. Shares can be traded only on the first day, when
claim `x` is quoted at `x`. Every schedule has its own finite exposure bound. -/
private def once : Menu ℕ ℚ := ⟨fun _ => Set.univ, fun i => if i = 0 then 1 else 0,
  fun i => by split <;> norm_num⟩

private def zeroPay : Unit → ℕ → ℚ := fun _ _ => 0
private def expensive : Market ℕ ℚ := fun _ x => x

theorem separate_bounds :
    IsLogicalInductorStream (.const Set.univ) zeroPay once.full.traders expensive ∧
    ¬ once.Limited (.const Set.univ) (gap zeroPay expensive) := by
  constructor
  · apply (once.fits_full.selection_iff (A := fun _ _ => 0) ?_ ?_).mpr
    · intro p _
      refine ⟨once.fee (gap zeroPay expensive () 0) 0 (p 0), fun N _ _ => ?_⟩
      unfold charge
      rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.mpr (Nat.succ_pos N))]
      intro i _ hi
      cases p i <;> simp [fee, once, hi]
    · exact fun _ _ _ => Or.inl fun _ _ => le_rfl
    · exact fun _ _ _ _ pos => ⟨0, fun _ _ => by simpa [zeroPay] using pos.le⟩
  · rintro ⟨B, h⟩
    obtain ⟨k, hk⟩ := exists_nat_gt B
    have bad := h (fun _ => some k) (fun _ _ _ => trivial) (by simp) 0 () trivial
    apply hk.not_ge
    simpa [charge, fee, once, gap, zeroPay, expensive] using bad

end Rati.LogicalInduction.Exposure.Examples
