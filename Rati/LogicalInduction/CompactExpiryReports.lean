/-
Copyright (c) 2026 Rati Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Rati.LogicalInduction.CompactExpiryGame
import Rati.LogicalInduction.CompactGameSequence

/-!
# What can an observer do with the expiry date?

A report with a constant answer throughout the menu can change
the protection decision by separating the menu from the limit
of its price rows. We characterize all safe report languages for
this example.
-/

namespace Rati.LogicalInduction.Compact

open Finset

namespace Game.Expiry

open BooleanFrontier
open Barrier (Solvent)
open Universal (Centered)

variable {n j k : ℕ} {p : ℕ → ℚ} {a : Gamble ℕ ℚ} {c : ℚ}

open Filter

theorem converges : Reports.Approximates price mid := by
  intro i ε pos
  cases i with
  | zero =>
    obtain ⟨m, high⟩ := exists_nat_gt (1 / ε)
    refine (eventually_ge_atTop m).mono fun j le => ?_
    rw [marker, mid, sub_add_cancel_left, abs_neg, abs_of_pos (stamp_pos _)]
    rw [stamp, div_le_iff₀ (by positivity)]
    have big := (div_lt_iff₀ pos).mp (high.trans_le (Nat.cast_le.mpr le))
    linarith only [big, pos]
  | succ i =>
    exact (eventually_gt_atTop i).mono fun j lt => by
      rw [flat lt.ne', mid, sub_self, abs_zero]
      exact pos.le

variable {I X : Type*} {R : Reports ℕ I X}

theorem test : R.Joint worlds pay menu ↔ R.Repeats price mid :=
  Reports.sequence_iff converges failure safe

theorem numerical : (Reports.plain ℕ).Joint worlds pay menu :=
  test.mpr fun _ l => ⟨l, le_rfl, fun i _ => i.elim⟩

theorem adaptive (C V : Type*) : Panel.Selects C V worlds pay menu :=
  (Reports.select (C := C) (V := V) (Reports.joint_iff.mp numerical)).adaptive

def above : Reports ℕ Unit Bool where
  ask _ p := decide (1 / 2 < p 0)
  read _ := (Reads.get 0).map fun y => decide (1 / 2 < y)

theorem identical (fit : p ∈ menu n) : above.ask () p = true := by
  obtain ⟨l, _, rfl⟩ := fit
  simp [above, marker, stamp_pos]

theorem detects : ¬ above.Repeats price mid := by
  intro again
  obtain ⟨l, le, hit⟩ := again {()} 0
  have eq := hit () (mem_singleton_self _)
  rw [identical (fits le)] at eq
  norm_num [above, mid] at eq

theorem one_bit :
    ∃ z, Legal above.view z ∧ Funded worlds pay z ∧ Defeats worlds pay menu z :=
  Reports.attack (fun ok => detects (test.mp (Reports.joint ok)))

theorem complete_menu : complete menu = menu := by
  have bad : ¬ (Reports.quotes ℕ).Repeats price mid := by
    intro again
    obtain ⟨l, _, hit⟩ := again {0} 0
    have eq : price l 0 = mid 0 := hit 0 (mem_singleton_self _)
    rw [marker, mid] at eq
    linarith only [stamp_pos l, eq]
  exact (show complete menu = (Reports.quotes ℕ).rows menu from
    funext fun _ => Reports.quotes_closure.symm).trans (Reports.unchanged converges bad)

theorem local_loss :
    ∃ z, Legal .exact z ∧ Funded worlds pay z ∧ Defeats worlds pay menu z :=
  local_attack (by rw [complete_menu]; exact failure)

end Game.Expiry

end Rati.LogicalInduction.Compact
