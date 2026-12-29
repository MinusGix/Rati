/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactRecallCriterion

/-!
# Choosing the stored bits

A trader allowed to remember the opening quote in square-numbered
rounds can force unbounded profit. Storing every opening up to an
arbitrary fixed cutoff does not suffice.
-/

namespace LogicalPortfolioTreesExamples

open Rati.LogicalInduction

open Compact Announcement Branch Recall

example {Φ World : Type*} {W : WorldStream World} {v : World → Φ → ℚ}
    {D : ℕ → Set (Φ → ℚ)} {J : Library Φ} {n : ℕ} (ok : Pieces W v D J n) :
    Panel.Individual W v D ↔ Panel.Joint W v D :=
  (Branch.criterion ok.resolves).1.trans (Branch.criterion ok.resolves).2.symm

open scoped Classical in
noncomputable def allow (U : Set ℕ) : Library Unit :=
  fun t => if t/2 ∈ U then oneBit t else ∅

theorem exact_record (U : Set ℕ) : visible (allow U) = U := by
  ext k
  by_cases hk : k ∈ U
  · have haveBit : k ∈ visible oneBit := by rw [all_visible]; trivial
    obtain ⟨x, ⟨mem, expr, bit⟩, diff⟩ := haveBit
    exact iff_of_true ⟨x, ⟨by simpa [allow, hk] using mem, expr, bit⟩, diff⟩ hk
  refine iff_of_false ?_ hk
  rintro ⟨x, ⟨mem, _, _⟩, _⟩
  simp [allow, hk] at mem

example : Attack worlds pay menus (allow (Set.range (fun i : ℕ => i^2))) := by
  rw [(threshold _).2, exact_record]
  exact fun n => ⟨n^2, Nat.le_self_pow (by decide : 2 ≠ 0) _, n, rfl⟩

example (n : ℕ) : Separate worlds pay menus (allow (Set.Iio n)) := by
  rw [(threshold _).1, exact_record]
  intro h
  obtain ⟨k, le, lt⟩ := h n
  exact (not_lt_of_ge le) lt

example : Separate worlds pay menus (fun _ => ∅) ∧
    ¬ Panel.Individual worlds pay menus ∧ ¬ Panel.Joint worlds pay menus :=
  Recall.separation

end LogicalPortfolioTreesExamples
