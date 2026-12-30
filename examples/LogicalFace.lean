/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.UniversalFace

/-!
# Three claims and one evidence update

Initially each coordinate can pay two. After one update exactly one
coordinate pays one and the others pay zero. Even factor five, the sum
of the two separate thresholds, fails the four-ticket test.
-/

namespace LogicalFaceExamples

open Rati.LogicalInduction.Universal Face

theorem persistence (F : ℚ) :
    PersistsAt (worlds 3) (payoff 2) 0 F ↔ 2 ≤ F :=
  persists_iff (by decide) le_rfl F

theorem one_date {n : ℕ} (hn : 0 < n) {F : ℚ} (pos : 0 < F) :
    (∀ ts : List (Bet 3 (2 : ℚ)), (∀ t ∈ ts, t.day = n) → (ts.map Ticket.shares).sum = 0 →
      (ts.map (Ticket.demand F)).sum ≤ 0) ↔ 3 ≤ F := by
  simpa using same_day_iff (by decide : 0 < 3) (by norm_num : (0 : ℚ) ≤ 2) hn pos

theorem all_dates {F : ℚ} (pos : 0 < F) :
    Balanced (worlds 3) (payoff 2) 0 F ↔ 6 ≤ F := by
  have h := balanced_iff (by decide : 0 < 3) (le_refl (2 : ℚ)) pos
  norm_num at h
  exact h

theorem four_tickets :
    ∃ ts : List (Bet 3 (2 : ℚ)), ts.length = 4 ∧ (ts.map Ticket.shares).sum = 0 ∧
      (ts.map (Ticket.demand 5)).sum = 1/5 := by
  refine ⟨certificate (by decide) (by norm_num) 0 (by decide : 0 < 1),
    certificate_length .., certificate_cancel .., ?_⟩
  rw [certificate_demand]
  norm_num

end LogicalFaceExamples
