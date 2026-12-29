/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.EffectiveRelay

/-!
# A calendar of overlapping open claims

A round selects an increasing list of sufficiently precise dates whose
claims are all open at one common date. The next round begins strictly
after the last selected claim of this round has closed.
-/

namespace Rati.LogicalInduction.Universal.Effective.Corner.Relay

open Finset

/-- At every fixed level of precision the number of simultaneously open
claims among earlier dates is unbounded. -/
def Deep (h a b : ℕ → ℕ) : Prop :=
  ∀ M K : ℕ, ∃ n, K < ((range n).filter fun i => n ≤ h i ∧ M ≤ a i ∧ M ≤ b i).card

/-- Only the first `length r` entries of the increasing sequence for round
`r` are used. The rest make the date function total. -/
structure Plan (h a b M : ℕ → ℕ) where
  start : ℕ → ℕ
  date : ℕ → ℕ → ℕ
  zero : start 0 = 0
  inc : StrictMono start
  order : ∀ r, StrictMono (date r)
  early : ∀ r i, start r ≤ date r i
  openAt : ∀ r i l, i < length r → l < length r → date r l ≤ h (date r i)
  closed : ∀ r i, i < length r → h (date r i) < start (r+1)
  fine : ∀ r i, i < length r → M r ≤ a (date r i) ∧ M r ≤ b (date r i)

private theorem later {S : Finset ℕ} {K s : ℕ} (large : K + s < S.card) :
    K < (S \ range s).card := by
  have bound := le_card_sdiff (range s) S
  rw [card_range] at bound
  omega

variable {h a b : ℕ → ℕ}

/-- Discarding any finite prefix still leaves enough simultaneous openings. -/
private theorem batch (many : Deep h a b) (s K p : ℕ) :
    ∃ d : ℕ → ℕ, StrictMono d ∧ (∀ i, s ≤ d i) ∧
      (∀ i l, i < K → l < K → d l ≤ h (d i)) ∧
      ∀ i < K, p ≤ a (d i) ∧ p ≤ b (d i) := by
  obtain ⟨n, wide⟩ := many p (K + s)
  let S := ((range n).filter fun i => n ≤ h i ∧ p ≤ a i ∧ p ≤ b i) \ range s
  have large : K < S.card := later wide
  let d (i : ℕ) :=
    if hi : i < K then S.orderEmbOfFin rfl ⟨i, hi.trans large⟩ else max s n + i
  have chosen (i : ℕ) (hi : i < K) :
      s ≤ d i ∧ d i < n ∧ n ≤ h (d i) ∧ p ≤ a (d i) ∧ p ≤ b (d i) := by
    have mem : d i ∈ S := by
      rw [show d i = S.orderEmbOfFin rfl ⟨i, hi.trans large⟩ from dite_eq_left hi]
      exact S.orderEmbOfFin_mem rfl _
    obtain ⟨good, late⟩ := mem_sdiff.mp mem
    obtain ⟨lt, rest⟩ := mem_filter.mp good
    exact ⟨le_of_not_gt fun e => late (mem_range.mpr e), mem_range.mp lt, rest⟩
  refine ⟨d, ?_, ?_, fun i l hi hl => (chosen l hl).2.1.le.trans (chosen i hi).2.2.1,
    fun i hi => (chosen i hi).2.2.2⟩
  · intro i j ij
    by_cases hj : j < K
    · simp only [d, dite_eq_left hj, dite_eq_left (ij.trans hj)]
      exact (S.orderEmbOfFin rfl).strictMono (Fin.mk_lt_mk.mpr ij)
    rw [show d j = max s n + j from dite_eq_right hj]
    by_cases hi : i < K
    · exact (chosen i hi).2.1.trans_le ((le_max_right ..).trans (Nat.le_add_right ..))
    rw [show d i = max s n + i from dite_eq_right hi]
    exact Nat.add_lt_add_left ij _
  intro i
  by_cases hi : i < K
  · exact (chosen i hi).1
  rw [show d i = max s n + i from dite_eq_right hi]
  exact (le_max_left ..).trans (Nat.le_add_right ..)

/-- The precision requirement may change arbitrarily from round to round. -/
theorem Deep.plan (many : Deep h a b) (M : ℕ → ℕ) : Nonempty (Plan h a b M) := by
  choose date order early live fine using fun r s => batch many s (length r) (M r)
  let next (r s : ℕ) := max s ((range (length r)).sup (h ∘ date r s)) + 1
  let start : ℕ → ℕ := Nat.rec 0 next
  refine ⟨⟨start, fun r => date r (start r), rfl, ?_, fun r => order r _,
    fun r => early r _, fun r => live r _, ?_, fun r => fine r _⟩⟩
  · exact strictMono_nat_of_lt_succ fun _ => Nat.lt_succ_of_le (le_max_left ..)
  intro r i hi
  have le : h (date r (start r) i) ≤ (range (length r)).sup (h ∘ date r (start r)) :=
    le_sup (f := h ∘ date r (start r)) (mem_range.mpr hi)
  exact Nat.lt_succ_of_le (le.trans (le_max_right ..))

theorem deep_id (h : ℕ → ℕ)
    (wide : ∀ K : ℕ, ∃ n, K < ((range n).filter fun i => n ≤ h i).card) :
    Deep h id id := by
  intro M K
  obtain ⟨n, hn⟩ := wide (K + M)
  refine ⟨n, (later hn).trans_le (card_le_card ?_)⟩
  intro i hi
  obtain ⟨good, late⟩ := mem_sdiff.mp hi
  obtain ⟨mem, live⟩ := mem_filter.mp good
  have le : M ≤ i := le_of_not_gt fun e => late (mem_range.mpr e)
  exact mem_filter.mpr ⟨mem, live, le, le⟩

end Rati.LogicalInduction.Universal.Effective.Corner.Relay
